/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Direct tests of the region split builder (`SplitMethod::create` with a
// `RegionEmission`) and of the call block it gives the host
// (`apply_code_changes`), on region candidates assembled from discovery's
// closures.

#include <gtest/gtest.h>
#include <json/value.h>

#include <algorithm>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "Debug.h"
#include "DexClass.h"
#include "DexPosition.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IRTypeChecker.h"
#include "MethodClosures.h"
#include "MethodSplitter.h"
#include "MethodSplittingConfig.h"
#include "MethodSplittingStats.h"
#include "RedexTest.h"
#include "RegionPlan.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "SplitNetSaving.h"
#include "SplittableClosures.h"
#include "TypeUtil.h"

namespace msi = method_splitting_impl;

class MethodSplitterRegionBuilderTest : public RedexTest {};

namespace {

// A new class holding one static method `bar:(I)V` with body `code`, its CFG
// built and normalized as the splitter leaves it.
DexMethod* make_host(const std::string& code) {
  static size_t classes = 0;
  const std::string cls_name =
      "LRegionBuilder" + std::to_string(classes++) + ";";
  ClassCreator cc(DexType::make_type(cls_name));
  cc.set_super(type::java_lang_Object());
  auto* m = DexMethod::make_method(cls_name + ".bar:(I)V")
                ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                assembler::ircode_from_string(code),
                                /* is_virtual */ false);
  m->set_deobfuscated_name(show(m));
  m->get_code()->build_cfg();
  cc.add_method(m);
  cc.create();
  msi::normalize_cfg_for_splitting(m);
  return m;
}

// The region closures discovery finds in `m`, owned by a `MethodClosures` as
// the splitter's are.
std::shared_ptr<msi::MethodClosures> discover(DexMethod* m) {
  auto rcfg = msi::reduce_cfg(m);
  msi::Stats stats;
  const msi::Config config{};
  auto closures = msi::RegionStrategy(config, stats).discover(m, *rcfg);
  const auto original_size = rcfg->code_size();
  return std::make_shared<msi::MethodClosures>(
      msi::MethodClosures{.method = m,
                          .original_size = original_size,
                          .rcfg = std::move(rcfg),
                          .closures = std::move(closures)});
}

// The closure whose head stores to a field named `<prefix>_0`.
const msi::Closure& closure_storing(const msi::MethodClosures& mcs,
                                    std::string_view prefix) {
  const std::string field = std::string(prefix) + "_0";
  for (const auto& c : mcs.closures) {
    for (const auto& mie : InstructionIterable(c.target)) {
      if (mie.insn->has_field() && mie.insn->get_field()->str() == field) {
        return c;
      }
    }
  }
  always_assert_log(false, "no region closure stores to %s", field.c_str());
  return mcs.closures.front();
}

// The region candidate of `closure`, which passes `v0` as its one parameter.
msi::SplittableClosure candidate(
    const std::shared_ptr<msi::MethodClosures>& mcs,
    const msi::Closure& closure) {
  msi::SplittableClosure sc{
      .method_closures = mcs,
      .switch_block = nullptr,
      .closures = {&closure},
      .grouped_heads = {closure.target->id()},
      .args = {msi::ClosureArgument{
          .reg = 0, .type = type::_int(), .def = nullptr}},
      .kind = msi::SplitKind::Region,
      .hot_split_kind = msi::HotSplitKind::HotCold,
  };
  sc.region_plan = msi::RegionPlan::make(sc.closures, msi::ReturnVoid{},
                                         /* dispatch */ nullptr);
  return sc;
}

// Builds the split of `sc` and applies it to the host, with the exits read
// from the live CFG at this point.
DexMethod* apply_split(
    const msi::SplittableClosure& sc,
    std::string_view name,
    const IRTypeCheckerConfig& type_checker_config = IRTypeCheckerConfig()) {
  auto exits = msi::resolve_live_exits(*sc.region_plan, sc.closures);
  always_assert(exits.has_value());
  const msi::RegionEmission emission{.plan = &*sc.region_plan, .exits = *exits};
  auto split = msi::SplitMethod::create(
      sc, sc.method_closures->method->get_class(), DexString::make_string(name),
      sc.get_arg_types(), type_checker_config, emission);
  split.add_to_target();
  split.apply_code_changes();
  return split.get_new_method();
}

size_t count_fields(DexMethod* m, std::string_view prefix) {
  size_t n = 0;
  for (const auto& mie : cfg::InstructionIterable(m->get_code()->cfg())) {
    if (mie.insn->has_field() &&
        mie.insn->get_field()->str().starts_with(prefix)) {
      n++;
    }
  }
  return n;
}

// The host block that invokes `split`.
cfg::Block* launchpad_of(DexMethod* host, const DexMethod* split) {
  for (auto* b : host->get_code()->cfg().blocks()) {
    for (const auto& mie : InstructionIterable(b)) {
      if (opcode::is_a_method_invoke(mie.insn->opcode()) &&
          mie.insn->get_method() == split) {
        return b;
      }
    }
  }
  return nullptr;
}

} // namespace

// The split of a cold block is a static void method that takes the block's
// argument, starts at a synthetic entry position, runs the block and returns
// from a block with a SourceBlock of its own. The call block replaces the
// block, calls the split and jumps to the continuation.
TEST_F(MethodSplitterRegionBuilderTest, ColdBlockBecomesSplitAndLaunchpad) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (.pos:dbg_0 "LFoo;.bar:(I)V" "Foo.java" 100)
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (.pos:dbg_1 "LFoo;.bar:(I)V" "Foo.java" 200)
      (sput v0 "LFoo;.cold_0:I")
      (sput v0 "LFoo;.cold_1:I")
      (sput v0 "LFoo;.cold_2:I")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )");
  auto mcs = discover(host);
  ASSERT_EQ(mcs->closures.size(), 1u);
  const auto& closure = mcs->closures.front();
  auto* rejoin = closure.region->rejoin_block();
  ASSERT_NE(rejoin, nullptr);
  auto sc = candidate(mcs, closure);
  auto* split = apply_split(sc, "bar$split$test");

  EXPECT_EQ(show(split->get_proto()), "(I)V");
  EXPECT_TRUE(is_static(split));
  auto& split_cfg = split->get_code()->cfg();
  EXPECT_EQ(count_fields(split, "cold_"), 3u) << show(split_cfg);
  EXPECT_EQ(count_fields(split, "rejoin_"), 0u) << show(split_cfg);
  // The synthetic entry position follows the load-params.
  const DexPosition* entry_pos = nullptr;
  for (const auto& mie : *split_cfg.entry_block()) {
    if (mie.type == MFLOW_POSITION) {
      entry_pos = mie.pos.get();
      break;
    }
  }
  ASSERT_NE(entry_pos, nullptr) << show(split_cfg);
  EXPECT_EQ(entry_pos->method,
            DexString::make_string(show_deobfuscated(split)));
  size_t returns = 0;
  for (auto* b : split_cfg.blocks()) {
    auto last = b->get_last_insn();
    if (last != b->end() && last->insn->opcode() == OPCODE_RETURN_VOID) {
      returns++;
      EXPECT_NE(source_blocks::get_first_source_block(b), nullptr);
    }
  }
  EXPECT_EQ(returns, 1u) << show(split_cfg);

  auto* launchpad = launchpad_of(host, split);
  ASSERT_NE(launchpad, nullptr) << show(host->get_code()->cfg());
  EXPECT_EQ(launchpad->goes_to(), rejoin);
  // The entry block runs whenever the launchpad calls the split, so it
  // carries the launchpad's source block.
  const auto* entry_sb =
      source_blocks::get_first_source_block(split_cfg.entry_block());
  const auto* launchpad_sb = source_blocks::get_first_source_block(launchpad);
  ASSERT_NE(entry_sb, nullptr) << show(split_cfg);
  ASSERT_NE(launchpad_sb, nullptr) << show(host->get_code()->cfg());
  EXPECT_TRUE(source_blocks::vals_equal(*entry_sb, *launchpad_sb))
      << show(split_cfg);
  // Nothing reaches the cold block any more.
  host->get_code()->cfg().simplify();
  EXPECT_EQ(count_fields(host, "cold_"), 0u) << show(host->get_code()->cfg());
}

// A cold block holding what constructor inlining leaves behind, `new-instance
// Sub` initialized by `Base.<init>`, becomes a split like any other block: the
// split type-checks under the same constructor rule as its host.
TEST_F(MethodSplitterRegionBuilderTest, ColdBlockWithASuperclassInitSplits) {
  ClassCreator base(DexType::make_type("LBuilderBase;"));
  base.set_super(type::java_lang_Object());
  auto* base_type = base.create()->get_type();
  ClassCreator sub(DexType::make_type("LBuilderSub;"));
  sub.set_super(base_type);
  sub.create();
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (new-instance "LBuilderSub;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LBuilderBase;.<init>:()V")
      (sput-object v1 "LFoo;.cold_0:LBuilderBase;")
      (sput v0 "LFoo;.cold_1:I")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )");
  auto mcs = discover(host);
  ASSERT_EQ(mcs->closures.size(), 1u);
  auto* split =
      apply_split(candidate(mcs, mcs->closures.front()), "bar$split$test");
  EXPECT_EQ(count_fields(split, "cold_"), 2u) << show(split->get_code()->cfg());
}

// The type check every region split gets when it is built runs with the
// build's own type checker settings (`ir_type_checker`), so a build that
// accepts an `invoke-super` to an interface method also accepts a split that
// copies it, and a build that rejects it stops at the split.
TEST_F(MethodSplitterRegionBuilderTest,
       SplitTypeCheckFollowsTheBuildOnInvokeSuper) {
  ClassCreator ic(DexType::make_type("LBuilderSuperIface;"));
  ic.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  ic.set_super(type::java_lang_Object());
  auto* iface = ic.create();
  auto* m_def = DexMethod::make_method("LBuilderSuperIface;.m:()V")
                    ->make_concrete(ACC_PUBLIC,
                                    assembler::ircode_from_string(R"(
      (
        (load-param-object v0)
        (return-void)
      ))"),
                                    /* is_virtual */ true);
  iface->add_method(m_def);
  ClassCreator caller(DexType::make_type("LBuilderSuperCaller;"));
  caller.set_super(type::java_lang_Object());
  caller.add_interface(iface->get_type());
  caller.create();
  const std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (new-instance "LBuilderSuperCaller;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Ljava/lang/Object;.<init>:()V")
      (invoke-super (v1) "LBuilderSuperIface;.m:()V")
      (sput v0 "LFoo;.cold_0:I")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )";
  // Splits the cold block of a new host in a build whose
  // `ir_type_checker.validate_invoke_super` is `validate_invoke_super`.
  auto split = [&](bool validate_invoke_super) {
    Json::Value json_conf;
    json_conf["ir_type_checker"]["validate_invoke_super"] =
        validate_invoke_super;
    ConfigFiles conf(json_conf);
    conf.parse_global_config();
    auto mcs = discover(make_host(code));
    always_assert(mcs->closures.size() == 1);
    return apply_split(
        candidate(mcs, mcs->closures.front()), "bar$split$test",
        *conf.get_global_config().get_config_by_name<IRTypeCheckerConfig>(
            "ir_type_checker"));
  };
  auto* built = split(/* validate_invoke_super */ false);
  size_t invoke_supers = 0;
  for (const auto& mie : cfg::InstructionIterable(built->get_code()->cfg())) {
    invoke_supers += mie.insn->opcode() == OPCODE_INVOKE_SUPER ? 1 : 0;
  }
  EXPECT_EQ(invoke_supers, 1u) << show(built->get_code()->cfg());
  try {
    split(/* validate_invoke_super */ true);
    ADD_FAILURE() << "the split of an illegal invoke-super was built";
  } catch (const RedexException& e) {
    const std::string what = e.what();
    EXPECT_NE(what.find("is not type-consistent at emission"),
              std::string::npos)
        << what;
    EXPECT_NE(what.find("illegal invoke-super"), std::string::npos) << what;
  }
}

// Two regions emitted one after the other: `b` jumps to `a`, and `a` is a
// region of its own. The split of `a` takes every edge into `a`, `b`'s goto
// included. The split of `b`, built next, must continue at `a`'s call block:
// `a` itself, which discovery recorded as `b`'s continuation, now runs only if
// something jumps to it again.
TEST_F(MethodSplitterRegionBuilderTest,
       ASecondRegionFollowsTheFirstSplitsLaunchpad) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :h2)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (sput v0 "LFoo;.bodyb_0:I")
      (sput v0 "LFoo;.bodyb_1:I")
      (goto :a)
      (:h2)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (:a)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sput v0 "LFoo;.bodya_0:I")
      (sput v0 "LFoo;.bodya_1:I")
      (goto :rejoin)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )");
  auto mcs = discover(host);
  ASSERT_EQ(mcs->closures.size(), 2u);
  const auto& region_a = closure_storing(*mcs, "bodya");
  const auto& region_b = closure_storing(*mcs, "bodyb");
  auto* a_block = region_a.target;
  EXPECT_EQ(region_b.region->rejoin_block(), a_block);

  auto sc_a = candidate(mcs, region_a);
  auto* split_a = apply_split(sc_a, "bar$split$test0");
  auto* launchpad_a = launchpad_of(host, split_a);
  ASSERT_NE(launchpad_a, nullptr);
  auto sc_b = candidate(mcs, region_b);
  auto exits_b = msi::resolve_live_exits(*sc_b.region_plan, sc_b.closures);
  ASSERT_TRUE(exits_b.has_value());
  EXPECT_EQ(std::get<msi::SharedExit>(*exits_b).target, launchpad_a);

  auto* split_b = apply_split(sc_b, "bar$split$test1");
  auto* launchpad_b = launchpad_of(host, split_b);
  ASSERT_NE(launchpad_b, nullptr);
  EXPECT_EQ(launchpad_b->goes_to(), launchpad_a);

  // No path reaches `a` any more, so dropping unreachable blocks leaves
  // neither body in the host.
  host->get_code()->cfg().simplify();
  EXPECT_EQ(count_fields(host, "bodya_"), 0u) << show(host->get_code()->cfg());
  EXPECT_EQ(count_fields(host, "bodyb_"), 0u) << show(host->get_code()->cfg());
  EXPECT_EQ(count_fields(split_a, "bodya_"), 2u);
  EXPECT_EQ(count_fields(split_b, "bodyb_"), 2u);
}

namespace {

// The block of `m` that ends in a switch.
cfg::Block* switch_of(DexMethod* m) {
  for (auto* b : m->get_code()->cfg().blocks()) {
    auto last = b->get_last_insn();
    if (last != b->end() && opcode::is_switch(last->insn->opcode())) {
      return b;
    }
  }
  return nullptr;
}

// The case key of each successor of the switch block `sw`, in its successor
// order; nullopt is the default edge.
std::vector<std::optional<int32_t>> switch_keys(const cfg::Block* sw) {
  std::vector<std::optional<int32_t>> keys;
  for (const auto* e : sw->succs()) {
    keys.push_back(e->case_key());
  }
  return keys;
}

// The target of the edge of `sw` with case key `key` (nullopt: the default).
cfg::Block* switch_target(const cfg::Block* sw, std::optional<int32_t> key) {
  for (const auto* e : sw->succs()) {
    if (e->case_key() == key) {
      return e->target();
    }
  }
  return nullptr;
}

// Whether `b` invokes `m`.
bool invokes(cfg::Block* b, const DexMethod* m) {
  for (const auto& mie : InstructionIterable(b)) {
    if (opcode::is_a_method_invoke(mie.insn->opcode()) &&
        mie.insn->get_method() == m) {
      return true;
    }
  }
  return false;
}

// The candidate that takes the cases `members` of the host switch `sw` into one
// switch group and passes the selector `v0` as its one argument. The split
// dispatches on a copy of `sw`.
msi::SplittableClosure fan_candidate(
    const std::shared_ptr<msi::MethodClosures>& mcs,
    cfg::Block* sw,
    std::vector<const msi::Closure*> members) {
  std::sort(members.begin(), members.end(),
            [](const msi::Closure* a, const msi::Closure* b) {
              return a->target->id() < b->target->id();
            });
  UnorderedSet<cfg::BlockId> heads;
  for (const auto* c : members) {
    heads.insert(c->target->id());
  }
  msi::SplittableClosure sc{
      .method_closures = mcs,
      .switch_block = sw,
      .closures = std::move(members),
      .grouped_heads = std::move(heads),
      .args = {msi::ClosureArgument{
          .reg = 0, .type = type::_int(), .def = nullptr}},
      .kind = msi::SplitKind::Region,
      .hot_split_kind = msi::HotSplitKind::HotCold,
  };
  const auto dispatch = msi::partition_switch(sw, sc.grouped_heads);
  sc.region_plan =
      msi::RegionPlan::make(sc.closures, msi::ReturnVoid{}, &dispatch);
  return sc;
}

} // namespace

// A switch group that takes the switch's default edge deletes its other grouped
// keys from the host switch: they fall through to the default, which now goes
// to the call block. The split's copy of the switch keeps the grouped key and
// the default, and drops the hot key.
TEST_F(MethodSplitterRegionBuilderTest, FanTakingTheDefaultDeletesItsKeys) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (switch v0 (:case0 :hot1))
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (sput v0 "LFoo;.dflt_0:I")
      (sput v0 "LFoo;.dflt_1:I")
      (goto :rejoin)
      (:case0 0)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      (sput v0 "LFoo;.case0_0:I")
      (sput v0 "LFoo;.case0_1:I")
      (goto :rejoin)
      (:hot1 1)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (sput v0 "LFoo;.hot1_0:I")
      (goto :rejoin)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )");
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  auto* hot1 = switch_target(sw, 1);
  auto mcs = discover(host);
  const auto& c0 = closure_storing(*mcs, "case0");
  const auto& dflt = closure_storing(*mcs, "dflt");
  auto* rejoin = c0.region->rejoin_block();
  ASSERT_EQ(dflt.region->rejoin_block(), rejoin);
  auto sc = fan_candidate(mcs, sw, {&c0, &dflt});
  EXPECT_EQ(sc.region_plan->host_switch_edit(),
            msi::HostSwitchEdit::DeleteGrouped);
  auto* split = apply_split(sc, "bar$split$test");

  auto& host_cfg = host->get_code()->cfg();
  auto host_keys = switch_keys(sw);
  std::sort(host_keys.begin(), host_keys.end());
  EXPECT_EQ(host_keys, (std::vector<std::optional<int32_t>>{std::nullopt, 1}))
      << show(host_cfg);
  EXPECT_EQ(switch_target(sw, 1), hot1);
  auto* launchpad = sw->goes_to();
  ASSERT_NE(launchpad, nullptr);
  EXPECT_TRUE(invokes(launchpad, split)) << show(host_cfg);
  EXPECT_EQ(launchpad->goes_to(), rejoin);

  auto* dispatcher = switch_of(split);
  ASSERT_NE(dispatcher, nullptr) << show(split->get_code()->cfg());
  auto split_keys = switch_keys(dispatcher);
  std::sort(split_keys.begin(), split_keys.end());
  EXPECT_EQ(split_keys, (std::vector<std::optional<int32_t>>{std::nullopt, 0}))
      << show(split->get_code()->cfg());
  EXPECT_EQ(count_fields(split, "dflt_"), 2u);
  EXPECT_EQ(count_fields(split, "case0_"), 2u);
  EXPECT_EQ(count_fields(split, "hot1_"), 0u);
  EXPECT_EQ(count_fields(split, "rejoin_"), 0u);

  host_cfg.simplify();
  EXPECT_EQ(count_fields(host, "dflt_"), 0u) << show(host_cfg);
  EXPECT_EQ(count_fields(host, "case0_"), 0u) << show(host_cfg);
}

// A switch group that leaves the default edge in the host cannot delete its
// keys: they would fall through to the hot default, and the cold cases would
// never run. So each grouped edge is retargeted to the call block. In the
// split's copy of the switch, the default leads to a fresh `return-void` that
// never runs, with a SourceBlock of its own.
TEST_F(MethodSplitterRegionBuilderTest, FanLeavingTheDefaultRetargetsItsKeys) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (switch v0 (:case0 :hot1 :case2))
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (sput v0 "LFoo;.hotd_0:I")
      (goto :rejoin)
      (:case0 0)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      (sput v0 "LFoo;.case0_0:I")
      (sput v0 "LFoo;.case0_1:I")
      (goto :rejoin)
      (:hot1 1)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (sput v0 "LFoo;.hot1_0:I")
      (goto :rejoin)
      (:case2 2)
      (.src_block "LFoo;.bar:(I)V" 4 (0.0 0.0))
      (sput v0 "LFoo;.case2_0:I")
      (sput v0 "LFoo;.case2_1:I")
      (goto :rejoin)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 5 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )");
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  auto* hot_default = switch_target(sw, std::nullopt);
  auto* hot1 = switch_target(sw, 1);
  auto mcs = discover(host);
  const auto& c0 = closure_storing(*mcs, "case0");
  const auto& c2 = closure_storing(*mcs, "case2");
  auto sc = fan_candidate(mcs, sw, {&c0, &c2});
  EXPECT_EQ(sc.region_plan->host_switch_edit(), msi::HostSwitchEdit::Retarget);
  auto* split = apply_split(sc, "bar$split$test");

  auto& host_cfg = host->get_code()->cfg();
  auto host_keys = switch_keys(sw);
  std::sort(host_keys.begin(), host_keys.end());
  EXPECT_EQ(host_keys,
            (std::vector<std::optional<int32_t>>{std::nullopt, 0, 1, 2}))
      << show(host_cfg);
  EXPECT_EQ(switch_target(sw, std::nullopt), hot_default);
  EXPECT_EQ(switch_target(sw, 1), hot1);
  auto* launchpad = switch_target(sw, 0);
  ASSERT_NE(launchpad, nullptr);
  EXPECT_EQ(switch_target(sw, 2), launchpad);
  EXPECT_TRUE(invokes(launchpad, split)) << show(host_cfg);
  EXPECT_EQ(launchpad->goes_to(), c0.region->rejoin_block());

  auto& split_cfg = split->get_code()->cfg();
  auto* dispatcher = switch_of(split);
  ASSERT_NE(dispatcher, nullptr) << show(split_cfg);
  auto split_keys = switch_keys(dispatcher);
  std::sort(split_keys.begin(), split_keys.end());
  EXPECT_EQ(split_keys,
            (std::vector<std::optional<int32_t>>{std::nullopt, 0, 2}))
      << show(split_cfg);
  auto* split_default = switch_target(dispatcher, std::nullopt);
  ASSERT_NE(split_default, nullptr);
  auto last = split_default->get_last_insn();
  ASSERT_NE(last, split_default->end()) << show(split_cfg);
  EXPECT_EQ(last->insn->opcode(), OPCODE_RETURN_VOID) << show(split_cfg);
  EXPECT_NE(source_blocks::get_first_source_block(split_default), nullptr)
      << show(split_cfg);
  EXPECT_EQ(count_fields(split, "hotd_"), 0u);
  EXPECT_EQ(count_fields(split, "hot1_"), 0u);

  host_cfg.simplify();
  EXPECT_EQ(count_fields(host, "case0_"), 0u) << show(host_cfg);
  EXPECT_EQ(count_fields(host, "case2_"), 0u) << show(host_cfg);
}

// The split's copy of the host switch loses the switch block's SourceBlock
// with the code it drops, so the builder gives it one modeled on the host
// switch's. The default return that never runs takes the switch's line.
TEST_F(MethodSplitterRegionBuilderTest,
       FanSwitchCopyKeepsTheSwitchProfileAndLine) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.pos:dbg_0 "LFoo;.bar:(I)V" "Foo.java" 300)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (switch v0 (:case0 :hot1 :case2))
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (sput v0 "LFoo;.hotd_0:I")
      (goto :rejoin)
      (:case0 0)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      (sput v0 "LFoo;.case0_0:I")
      (sput v0 "LFoo;.case0_1:I")
      (goto :rejoin)
      (:hot1 1)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (sput v0 "LFoo;.hot1_0:I")
      (goto :rejoin)
      (:case2 2)
      (.src_block "LFoo;.bar:(I)V" 4 (0.0 0.0))
      (sput v0 "LFoo;.case2_0:I")
      (sput v0 "LFoo;.case2_1:I")
      (goto :rejoin)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 5 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )");
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  auto mcs = discover(host);
  const auto& c0 = closure_storing(*mcs, "case0");
  const auto& c2 = closure_storing(*mcs, "case2");
  auto sc = fan_candidate(mcs, sw, {&c0, &c2});
  auto* split = apply_split(sc, "bar$split$test");

  auto& split_cfg = split->get_code()->cfg();
  auto* dispatcher = switch_of(split);
  ASSERT_NE(dispatcher, nullptr) << show(split_cfg);
  EXPECT_NE(source_blocks::get_first_source_block(dispatcher), nullptr)
      << show(split_cfg);
  auto* split_default = switch_target(dispatcher, std::nullopt);
  ASSERT_NE(split_default, nullptr);
  DexPosition* own = nullptr;
  for (auto& mie : *split_default) {
    if (mie.type == MFLOW_POSITION) {
      own = mie.pos.get();
      break;
    }
  }
  ASSERT_NE(own, nullptr) << show(split_cfg);
  EXPECT_EQ(own->line, 300u);
}

// The split's copy of the switch keeps exactly the grouped keys, two of which
// share a case, and deletes every edge into a case it does not take, so those
// keys leave its payload table too.
TEST_F(MethodSplitterRegionBuilderTest, FanSwitchCopyKeepsOnlyGroupedKeys) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (switch v0 (:hot0 :cold1 :cold2 :cold3 :hot4))
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (sput v0 "LFoo;.hotd_0:I")
      (goto :rejoin)
      (:hot0 0)
      (:hot4 4)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput v0 "LFoo;.hot_0:I")
      (goto :rejoin)
      (:cold1 1)
      (:cold3 3)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sput v0 "LFoo;.odd_0:I")
      (sput v0 "LFoo;.odd_1:I")
      (goto :rejoin)
      (:cold2 2)
      (.src_block "LFoo;.bar:(I)V" 4 (0.0 0.0))
      (sput v0 "LFoo;.two_0:I")
      (sput v0 "LFoo;.two_1:I")
      (goto :rejoin)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 5 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )");
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  auto mcs = discover(host);
  const auto& odd = closure_storing(*mcs, "odd");
  const auto& two = closure_storing(*mcs, "two");
  auto sc = fan_candidate(mcs, sw, {&odd, &two});
  auto* split = apply_split(sc, "bar$split$test");

  auto& split_cfg = split->get_code()->cfg();
  auto* dispatcher = switch_of(split);
  ASSERT_NE(dispatcher, nullptr) << show(split_cfg);
  auto split_keys = switch_keys(dispatcher);
  std::sort(split_keys.begin(), split_keys.end());
  EXPECT_EQ(split_keys,
            (std::vector<std::optional<int32_t>>{std::nullopt, 1, 2, 3}))
      << show(split_cfg);
  EXPECT_EQ(switch_target(dispatcher, 1), switch_target(dispatcher, 3));
  EXPECT_EQ(count_fields(split, "odd_"), 2u);
  EXPECT_EQ(count_fields(split, "two_"), 2u);
  EXPECT_EQ(count_fields(split, "hot_"), 0u);

  auto* launchpad = switch_target(sw, 1);
  ASSERT_NE(launchpad, nullptr);
  EXPECT_TRUE(invokes(launchpad, split)) << show(host->get_code()->cfg());
  EXPECT_EQ(switch_target(sw, 2), launchpad);
  EXPECT_EQ(switch_target(sw, 3), launchpad);
}

namespace {

// `candidate(closure)`, but returning `v1` and `v2` in one `int[]`.
msi::SplittableClosure int_array_candidate(
    const std::shared_ptr<msi::MethodClosures>& mcs,
    const msi::Closure& closure) {
  auto sc = candidate(mcs, closure);
  msi::ReturnArray array{.element = type::_int(), .elements = {}};
  for (reg_t r : {1, 2}) {
    array.elements.push_back({.value = {.reg = r, .type = type::_int()},
                              .unpack = msi::Unpack::Plain});
  }
  sc.region_plan = msi::RegionPlan::make(sc.closures, std::move(array),
                                         /* dispatch */ nullptr);
  return sc;
}

// The register each `aput` (`aget`) of `b` stores (loads), with the literal
// index the `const` before it put in its index register, in block order.
std::vector<std::pair<reg_t, int64_t>> array_accesses(cfg::Block* b,
                                                      IROpcode op) {
  std::vector<std::pair<reg_t, int64_t>> out;
  std::optional<int64_t> index;
  IRInstruction* aget = nullptr;
  for (const auto& mie : InstructionIterable(b)) {
    auto* insn = mie.insn;
    if (insn->opcode() == OPCODE_CONST) {
      index = insn->get_literal();
    } else if (insn->opcode() == op && op == OPCODE_APUT) {
      out.emplace_back(insn->src(0), index.value_or(-1));
    } else if (insn->opcode() == op) {
      aget = insn;
    } else if (insn->opcode() == IOPCODE_MOVE_RESULT_PSEUDO &&
               aget != nullptr) {
      out.emplace_back(insn->dest(), index.value_or(-1));
      aget = nullptr;
    }
  }
  return out;
}

} // namespace

// A split returning two results in an `int[]` allocates the array, stores each
// value at its index and returns the array. The call block moves the array out
// of the call's result, loads each element back into the register the value
// had, then jumps to the continuation.
TEST_F(MethodSplitterRegionBuilderTest,
       ArrayReturnIsBuiltInTheSplitAndUnpackedInTheHost) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :cold)
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (goto :rejoin)
      (:cold)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      (add-int v1 v0 v0)
      (mul-int v2 v0 v0)
      (sput v0 "LFoo;.cold_0:I")
      (sput v0 "LFoo;.cold_1:I")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )");
  auto mcs = discover(host);
  const auto& cold = closure_storing(*mcs, "cold");
  auto* rejoin = cold.region->rejoin_block();
  auto sc = int_array_candidate(mcs, cold);
  auto* split = apply_split(sc, "bar$split$test");

  auto& split_cfg = split->get_code()->cfg();
  EXPECT_EQ(split->get_proto()->get_rtype(),
            type::make_array_type(type::_int()));
  cfg::Block* epilogue = nullptr;
  for (auto* b : split_cfg.blocks()) {
    auto last = b->get_last_insn();
    if (last != b->end() && last->insn->opcode() == OPCODE_RETURN_OBJECT) {
      ASSERT_EQ(epilogue, nullptr) << show(split_cfg);
      epilogue = b;
    }
  }
  ASSERT_NE(epilogue, nullptr) << show(split_cfg);
  size_t new_arrays = 0;
  for (const auto& mie : InstructionIterable(epilogue)) {
    new_arrays += mie.insn->opcode() == OPCODE_NEW_ARRAY ? 1 : 0;
  }
  EXPECT_EQ(new_arrays, 1u) << show(split_cfg);
  EXPECT_EQ(array_accesses(epilogue, OPCODE_APUT),
            (std::vector<std::pair<reg_t, int64_t>>{{1, 0}, {2, 1}}))
      << show(split_cfg);

  auto& host_cfg = host->get_code()->cfg();
  auto* launchpad = launchpad_of(host, split);
  ASSERT_NE(launchpad, nullptr) << show(host_cfg);
  size_t move_results = 0;
  for (const auto& mie : InstructionIterable(launchpad)) {
    move_results += mie.insn->opcode() == OPCODE_MOVE_RESULT_OBJECT ? 1 : 0;
  }
  EXPECT_EQ(move_results, 1u) << show(host_cfg);
  EXPECT_EQ(array_accesses(launchpad, OPCODE_AGET),
            (std::vector<std::pair<reg_t, int64_t>>{{1, 0}, {2, 1}}))
      << show(host_cfg);
  EXPECT_EQ(launchpad->goes_to(), rejoin) << show(host_cfg);
}

// Each block that leaves the region gets a return block of its own that builds
// and returns the array: one per exit site, the count the cost model charges.
TEST_F(MethodSplitterRegionBuilderTest, ArrayEpilogueForEachExitSite) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :cold)
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (goto :rejoin)
      (:cold)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      (add-int v1 v0 v0)
      (mul-int v2 v0 v0)
      (sput v0 "LFoo;.cold_0:I")
      (if-nez v1 :arm)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sput v0 "LFoo;.armA_0:I")
      (goto :rejoin)
      (:arm)
      (.src_block "LFoo;.bar:(I)V" 4 (0.0 0.0))
      (sput v0 "LFoo;.armB_0:I")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 5 (1.0 1.0))
      (sput v0 "LFoo;.rejoin_0:I")
      (return-void)
    )
  )");
  auto mcs = discover(host);
  const auto& cold = closure_storing(*mcs, "cold");
  ASSERT_EQ(cold.region->members.exit_sites().size(), 2u);
  auto* split = apply_split(int_array_candidate(mcs, cold), "bar$split$test");
  size_t returns = 0;
  for (const auto& mie : cfg::InstructionIterable(split->get_code()->cfg())) {
    returns += mie.insn->opcode() == OPCODE_RETURN_OBJECT ? 1 : 0;
  }
  EXPECT_EQ(returns, 2u) << show(split->get_code()->cfg());
}

namespace {

// A switch with two cold cases that continue at different blocks, `joina`
// and `joinb`, beside a hot default.
DexMethod* make_rejoins_apart_host() {
  return make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (switch v0 (:case0 :case1))
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (sput v0 "LFoo;.hotd_0:I")
      (goto :joina)
      (:case0 0)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      (sput v0 "LFoo;.case0_0:I")
      (sput v0 "LFoo;.case0_1:I")
      (goto :joina)
      (:case1 1)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sput v0 "LFoo;.case1_0:I")
      (sput v0 "LFoo;.case1_1:I")
      (goto :joinb)
      (:joina)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (sput v0 "LFoo;.joina_0:I")
      (return-void)
      (:joinb)
      (.src_block "LFoo;.bar:(I)V" 5 (1.0 1.0))
      (sput v0 "LFoo;.joinb_0:I")
      (return-void)
    )
  )");
}

} // namespace

// A switch group whose cases have different continuations gets one call block
// per continuation: each invokes the split and jumps to its continuation.
TEST_F(MethodSplitterRegionBuilderTest,
       FanWhoseCasesContinueApartGetsALaunchpadPerRejoin) {
  auto* host = make_rejoins_apart_host();
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  auto* hot_default = switch_target(sw, std::nullopt);
  auto mcs = discover(host);
  const auto& c0 = closure_storing(*mcs, "case0");
  const auto& c1 = closure_storing(*mcs, "case1");
  auto* joina = c0.region->rejoin_block();
  auto* joinb = c1.region->rejoin_block();
  ASSERT_NE(joina, joinb);
  auto sc = fan_candidate(mcs, sw, {&c0, &c1});
  EXPECT_TRUE(std::holds_alternative<msi::ExitPerCase>(sc.region_plan->exit()));
  auto* split = apply_split(sc, "bar$split$test");

  auto& host_cfg = host->get_code()->cfg();
  EXPECT_EQ(switch_target(sw, std::nullopt), hot_default);
  auto* launchpad0 = switch_target(sw, 0);
  auto* launchpad1 = switch_target(sw, 1);
  ASSERT_NE(launchpad0, nullptr);
  ASSERT_NE(launchpad1, nullptr);
  EXPECT_NE(launchpad0, launchpad1) << show(host_cfg);
  EXPECT_TRUE(invokes(launchpad0, split)) << show(host_cfg);
  EXPECT_TRUE(invokes(launchpad1, split)) << show(host_cfg);
  EXPECT_EQ(launchpad0->goes_to(), joina) << show(host_cfg);
  EXPECT_EQ(launchpad1->goes_to(), joinb) << show(host_cfg);

  auto* dispatcher = switch_of(split);
  ASSERT_NE(dispatcher, nullptr) << show(split->get_code()->cfg());
  auto split_keys = switch_keys(dispatcher);
  std::sort(split_keys.begin(), split_keys.end());
  EXPECT_EQ(split_keys,
            (std::vector<std::optional<int32_t>>{std::nullopt, 0, 1}))
      << show(split->get_code()->cfg());
  EXPECT_EQ(count_fields(split, "case0_"), 2u);
  EXPECT_EQ(count_fields(split, "case1_"), 2u);
  EXPECT_EQ(count_fields(split, "join"), 0u);

  host_cfg.simplify();
  EXPECT_EQ(count_fields(host, "case0_"), 0u) << show(host_cfg);
  EXPECT_EQ(count_fields(host, "case1_"), 0u) << show(host_cfg);
}

// A case that falls through into another grouped case continues where that case
// continues. Case 0's own region ends at case 1's head, but the split runs case
// 0 on into case 1, so the call block for key 0 must not jump back to case 1's
// head: the host would run case 1 a second time. Both cases continue at `join`,
// so the switch group has one call block.
TEST_F(MethodSplitterRegionBuilderTest,
       FanCaseThatFallsThroughContinuesWhereTheNextCaseDoes) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (switch v0 (:case0 :case1))
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (sput v0 "LFoo;.hotd_0:I")
      (goto :join)
      (:case0 0)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      (sput v0 "LFoo;.case0_0:I")
      (sput v0 "LFoo;.case0_1:I")
      (:case1 1)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sput v0 "LFoo;.case1_0:I")
      (sput v0 "LFoo;.case1_1:I")
      (goto :join)
      (:join)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (sput v0 "LFoo;.join_0:I")
      (return-void)
    )
  )");
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  auto mcs = discover(host);
  const auto& c0 = closure_storing(*mcs, "case0");
  const auto& c1 = closure_storing(*mcs, "case1");
  ASSERT_EQ(c0.region->rejoin_block(), c1.target);
  auto* join = c1.region->rejoin_block();
  auto sc = fan_candidate(mcs, sw, {&c0, &c1});
  EXPECT_TRUE(std::holds_alternative<msi::ExitShared>(sc.region_plan->exit()));
  auto* split = apply_split(sc, "bar$split$test");

  auto& host_cfg = host->get_code()->cfg();
  auto* launchpad = switch_target(sw, 0);
  ASSERT_NE(launchpad, nullptr);
  EXPECT_TRUE(invokes(launchpad, split)) << show(host_cfg);
  EXPECT_EQ(switch_target(sw, 1), launchpad) << show(host_cfg);
  EXPECT_EQ(launchpad->goes_to(), join) << show(host_cfg);
  EXPECT_EQ(count_fields(split, "case0_"), 2u)
      << show(split->get_code()->cfg());
  EXPECT_EQ(count_fields(split, "case1_"), 2u)
      << show(split->get_code()->cfg());
  host_cfg.simplify();
  EXPECT_EQ(count_fields(host, "case0_"), 0u) << show(host_cfg);
  EXPECT_EQ(count_fields(host, "case1_"), 0u) << show(host_cfg);
}

// Switch edges into cases with one continuation share that continuation's call
// block, so the host gets one call block per continuation, the number
// `split_net_saving` charges. Here keys 1 and 3 share a case, and that case and
// the case of key 2 both continue at `joina`.
TEST_F(MethodSplitterRegionBuilderTest,
       PerCaseFanGetsOneLaunchpadPerContinuation) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (switch v0 (:cold1 :cold2 :cold3 :cold4))
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (sput v0 "LFoo;.hotd_0:I")
      (goto :joina)
      (:cold1 1)
      (:cold3 3)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      (sput v0 "LFoo;.odd_0:I")
      (sput v0 "LFoo;.odd_1:I")
      (goto :joina)
      (:cold2 2)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sput v0 "LFoo;.two_0:I")
      (sput v0 "LFoo;.two_1:I")
      (goto :joina)
      (:cold4 4)
      (.src_block "LFoo;.bar:(I)V" 4 (0.0 0.0))
      (sput v0 "LFoo;.four_0:I")
      (sput v0 "LFoo;.four_1:I")
      (goto :joinb)
      (:joina)
      (.src_block "LFoo;.bar:(I)V" 5 (1.0 1.0))
      (sput v0 "LFoo;.joina_0:I")
      (return-void)
      (:joinb)
      (.src_block "LFoo;.bar:(I)V" 6 (1.0 1.0))
      (sput v0 "LFoo;.joinb_0:I")
      (return-void)
    )
  )");
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  auto mcs = discover(host);
  const auto& odd = closure_storing(*mcs, "odd");
  const auto& two = closure_storing(*mcs, "two");
  const auto& four = closure_storing(*mcs, "four");
  auto* joina = odd.region->rejoin_block();
  ASSERT_EQ(two.region->rejoin_block(), joina);
  auto* joinb = four.region->rejoin_block();
  ASSERT_NE(joinb, joina);
  auto sc = fan_candidate(mcs, sw, {&odd, &two, &four});
  const auto* per_case = std::get_if<msi::ExitPerCase>(&sc.region_plan->exit());
  ASSERT_NE(per_case, nullptr);
  EXPECT_EQ(per_case->continuations, 2u);
  auto* split = apply_split(sc, "bar$split$test");

  auto& host_cfg = host->get_code()->cfg();
  size_t launchpads = 0;
  for (auto* b : host_cfg.blocks()) {
    launchpads += invokes(b, split) ? 1 : 0;
  }
  EXPECT_EQ(launchpads, per_case->continuations) << show(host_cfg);
  auto* launchpad_a = switch_target(sw, 1);
  ASSERT_NE(launchpad_a, nullptr);
  EXPECT_TRUE(invokes(launchpad_a, split)) << show(host_cfg);
  EXPECT_EQ(launchpad_a->goes_to(), joina) << show(host_cfg);
  EXPECT_EQ(switch_target(sw, 2), launchpad_a) << show(host_cfg);
  EXPECT_EQ(switch_target(sw, 3), launchpad_a) << show(host_cfg);
  auto* launchpad_b = switch_target(sw, 4);
  ASSERT_NE(launchpad_b, nullptr);
  EXPECT_NE(launchpad_b, launchpad_a) << show(host_cfg);
  EXPECT_TRUE(invokes(launchpad_b, split)) << show(host_cfg);
  EXPECT_EQ(launchpad_b->goes_to(), joinb) << show(host_cfg);
}

// The call block of a continuation copies the SourceBlock of the case with the
// lowest key that continues there, whatever order earlier CFG edits left the
// switch's successor list in. Here cases 1 and 2 continue at `joina`, only case
// 1's head has a SourceBlock, and key 2's edge comes first in the list.
TEST_F(MethodSplitterRegionBuilderTest,
       PerCaseCallBlockCopiesTheSourceBlockOfTheLowestKey) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (switch v0 (:cold1 :cold2 :cold3))
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (sput v0 "LFoo;.hotd_0:I")
      (goto :joina)
      (:cold1 1)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      (sput v0 "LFoo;.one_0:I")
      (sput v0 "LFoo;.one_1:I")
      (goto :joina)
      (:cold2 2)
      (sput v0 "LFoo;.two_0:I")
      (sput v0 "LFoo;.two_1:I")
      (goto :joina)
      (:cold3 3)
      (.src_block "LFoo;.bar:(I)V" 4 (0.0 0.0))
      (sput v0 "LFoo;.three_0:I")
      (sput v0 "LFoo;.three_1:I")
      (goto :joinb)
      (:joina)
      (.src_block "LFoo;.bar:(I)V" 5 (1.0 1.0))
      (sput v0 "LFoo;.joina_0:I")
      (return-void)
      (:joinb)
      (.src_block "LFoo;.bar:(I)V" 6 (1.0 1.0))
      (sput v0 "LFoo;.joinb_0:I")
      (return-void)
    )
  )");
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  // Retargeting an edge to its own target moves it to the end of the list.
  const std::vector<cfg::Edge*> edges(sw->succs().begin(), sw->succs().end());
  for (auto* e : edges) {
    if (e->case_key() == 1) {
      host->get_code()->cfg().set_edge_target(e, e->target());
    }
  }
  auto keys = switch_keys(sw);
  ASSERT_LT(std::find(keys.begin(), keys.end(), 2),
            std::find(keys.begin(), keys.end(), 1));
  auto mcs = discover(host);
  const auto& one = closure_storing(*mcs, "one");
  const auto& two = closure_storing(*mcs, "two");
  const auto& three = closure_storing(*mcs, "three");
  auto sc = fan_candidate(mcs, sw, {&one, &two, &three});
  ASSERT_TRUE(std::holds_alternative<msi::ExitPerCase>(sc.region_plan->exit()));
  auto* split = apply_split(sc, "bar$split$test");

  auto& host_cfg = host->get_code()->cfg();
  auto* launchpad_a = switch_target(sw, 1);
  ASSERT_NE(launchpad_a, nullptr);
  EXPECT_EQ(switch_target(sw, 2), launchpad_a) << show(host_cfg);
  EXPECT_TRUE(invokes(launchpad_a, split)) << show(host_cfg);
  EXPECT_NE(source_blocks::get_first_source_block(launchpad_a), nullptr)
      << show(host_cfg);
}

// Defensively, a switch group planned for cases with different continuations,
// whose cases all have one continuation by the time it is applied, gets one
// call block for all of them.
TEST_F(MethodSplitterRegionBuilderTest,
       PerCaseFanWhoseCasesNowContinueTogetherSharesOneLaunchpad) {
  auto* host = make_rejoins_apart_host();
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  auto mcs = discover(host);
  const auto& c0 = closure_storing(*mcs, "case0");
  const auto& c1 = closure_storing(*mcs, "case1");
  auto* joina = c0.region->rejoin_block();
  ASSERT_NE(c1.region->rejoin_block(), joina);
  auto sc = fan_candidate(mcs, sw, {&c0, &c1});
  ASSERT_TRUE(std::holds_alternative<msi::ExitPerCase>(sc.region_plan->exit()));
  // Case 1 now continues where case 0 does.
  auto exits = c1.region->members.exit_edges();
  ASSERT_EQ(exits.size(), 1u);
  host->get_code()->cfg().set_edge_target(exits.front(), joina);
  auto* split = apply_split(sc, "bar$split$test");

  auto& host_cfg = host->get_code()->cfg();
  auto* launchpad = switch_target(sw, 0);
  ASSERT_NE(launchpad, nullptr);
  EXPECT_EQ(switch_target(sw, 1), launchpad) << show(host_cfg);
  EXPECT_TRUE(invokes(launchpad, split)) << show(host_cfg);
  EXPECT_EQ(launchpad->goes_to(), joina) << show(host_cfg);
}

// The split's copy of code the host still runs gets zero counts, as for any
// region: here case 1's head is also entered from outside the switch, so the
// host keeps all of case 1, and only the host's copy keeps the count a later
// SourceBlock of case 1 carries.
TEST_F(MethodSplitterRegionBuilderTest,
       PerCaseFanZeroesTheCountsOfCodeTheHostKeeps) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :ext)
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (switch v0 (:case0 :case1))
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput v0 "LFoo;.hotd_0:I")
      (goto :joina)
      (:case0 0)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sput v0 "LFoo;.case0_0:I")
      (sput v0 "LFoo;.case0_1:I")
      (goto :joina)
      (:ext)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (sput v0 "LFoo;.ext_0:I")
      (:case1 1)
      (.src_block "LFoo;.bar:(I)V" 5 (0.0 0.0))
      (sput v0 "LFoo;.case1_0:I")
      (if-eqz v0 :case1b)
      (.src_block "LFoo;.bar:(I)V" 6 (0.0 0.0))
      (sput v0 "LFoo;.case1a_0:I")
      (.src_block "LFoo;.bar:(I)V" 7 (5.0 1.0))
      (sput v0 "LFoo;.case1a_1:I")
      (goto :joinb)
      (:case1b)
      (.src_block "LFoo;.bar:(I)V" 8 (0.0 0.0))
      (sput v0 "LFoo;.case1b_0:I")
      (goto :joinb)
      (:joina)
      (.src_block "LFoo;.bar:(I)V" 9 (1.0 1.0))
      (sput v0 "LFoo;.joina_0:I")
      (return-void)
      (:joinb)
      (.src_block "LFoo;.bar:(I)V" 10 (1.0 1.0))
      (sput v0 "LFoo;.joinb_0:I")
      (return-void)
    )
  )");
  auto* sw = switch_of(host);
  ASSERT_NE(sw, nullptr);
  auto mcs = discover(host);
  const auto& c0 = closure_storing(*mcs, "case0");
  const auto& c1 = closure_storing(*mcs, "case1");
  ASSERT_NE(c0.region->rejoin_block(), c1.region->rejoin_block());
  auto sc = fan_candidate(mcs, sw, {&c0, &c1});
  ASSERT_TRUE(std::holds_alternative<msi::ExitPerCase>(sc.region_plan->exit()));
  auto* split = apply_split(sc, "bar$split$test");

  // The count of SourceBlock 7 in the block of `m` that holds it.
  auto count_of_sb7 = [](DexMethod* m) -> std::optional<float> {
    std::optional<float> val;
    for (auto* b : m->get_code()->cfg().blocks()) {
      source_blocks::foreach_source_block(b, [&](const auto* sb) {
        if (sb->id == 7) {
          val = sb->get_val(0);
        }
      });
    }
    return val;
  };
  EXPECT_EQ(count_of_sb7(split), std::optional<float>{0.0f})
      << show(split->get_code()->cfg());
  EXPECT_EQ(count_of_sb7(host), std::optional<float>{5.0f})
      << show(host->get_code()->cfg());
}

// A split that returns two objects in an `Object[]`: it stores each with
// `aput-object`, and the call block loads each back with `aget-object`. The
// `Object` element needs nothing more. The `String` element is cast back,
// without which the host's `sput-object` of it into a `String` field would not
// verify.
TEST_F(MethodSplitterRegionBuilderTest,
       ObjectArrayCastsBackOnlyPreciseElements) {
  auto* host = make_host(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (sget-object "LFoo;.hot_0:Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (sget-object "LFoo;.hot_1:Ljava/lang/String;")
      (move-result-pseudo-object v2)
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (sget-object "LFoo;.cold_0:Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (sget-object "LFoo;.cold_1:Ljava/lang/String;")
      (move-result-pseudo-object v2)
      (sput v0 "LFoo;.cold_2:I")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput-object v1 "LFoo;.rejoin_0:Ljava/lang/Object;")
      (sput-object v2 "LFoo;.rejoin_1:Ljava/lang/String;")
      (return-void)
    )
  )");
  auto mcs = discover(host);
  ASSERT_EQ(mcs->closures.size(), 1u);
  const auto& closure = mcs->closures.front();
  ASSERT_EQ(closure.region->live_outs, (std::vector<reg_t>{1, 2}));
  auto sc = candidate(mcs, closure);
  msi::ReturnArray array{.element = type::java_lang_Object(), .elements = {}};
  array.elements.push_back(
      {.value = {.reg = 1, .type = type::java_lang_Object()},
       .unpack = msi::Unpack::Plain});
  array.elements.push_back(
      {.value = {.reg = 2, .type = type::java_lang_String()},
       .unpack = msi::Unpack::Cast});
  sc.region_plan = msi::RegionPlan::make(sc.closures, std::move(array),
                                         /* dispatch */ nullptr);
  auto* split = apply_split(sc, "bar$split$test");

  EXPECT_EQ(show(split->get_proto()), "(I)[Ljava/lang/Object;");
  size_t aputs = 0;
  for (const auto& mie : cfg::InstructionIterable(split->get_code()->cfg())) {
    aputs += mie.insn->opcode() == OPCODE_APUT_OBJECT ? 1 : 0;
  }
  EXPECT_EQ(aputs, 2u) << show(split->get_code()->cfg());

  auto* launchpad = launchpad_of(host, split);
  ASSERT_NE(launchpad, nullptr) << show(host->get_code()->cfg());
  size_t agets = 0;
  std::vector<const IRInstruction*> casts;
  for (const auto& mie : InstructionIterable(launchpad)) {
    agets += mie.insn->opcode() == OPCODE_AGET_OBJECT ? 1 : 0;
    if (mie.insn->opcode() == OPCODE_CHECK_CAST) {
      casts.push_back(mie.insn);
    }
  }
  EXPECT_EQ(agets, 2u) << show(launchpad);
  ASSERT_EQ(casts.size(), 1u) << show(launchpad);
  EXPECT_EQ(casts[0]->get_type(), type::java_lang_String());
  EXPECT_EQ(casts[0]->src(0), 2u);

  for (auto* m : {host, split}) {
    m->get_code()->cfg().simplify();
    IRTypeChecker checker(m);
    checker.run();
    EXPECT_TRUE(checker.good()) << checker.what() << show(m->get_code()->cfg());
  }
}
