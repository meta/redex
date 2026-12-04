/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// A boxed element of an `Object[]` return, on its own: the code that boxes it
// in the split and unboxes it in the call block, what the net saving charges
// for that code, and the method-refs and type-refs the dex is charged for it.

#include <gtest/gtest.h>

#include <memory>
#include <vector>

#include "ControlFlow.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexLimits.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IRTypeChecker.h"
#include "InitClassesWithSideEffects.h"
#include "MethodSplitter.h"
#include "RedexTest.h"
#include "RegionPlan.h"
#include "Show.h"
#include "SplitNetSaving.h"
#include "SplitRefBudget.h"
#include "SwitchFixture.h"
#include "TypeUtil.h"

namespace msi = method_splitting_impl;
using method_splitting_test::region_closure;
using method_splitting_test::SwitchFixture;

class MethodSplitterRegionBoxedElementTest : public RedexTest {};

namespace {

// Every primitive kind an `Object[]` return can box.
std::vector<const DexType*> boxed_kinds() {
  return {type::_boolean(), type::_byte(), type::_char(),
          type::_short(),   type::_int(),  type::_float()};
}

// The opcodes of `b`, in order.
std::vector<IROpcode> opcodes_of(cfg::Block* b) {
  std::vector<IROpcode> out;
  for (const auto& mie : InstructionIterable(b)) {
    out.push_back(mie.insn->opcode());
  }
  return out;
}

// A region whose split returns `first` and an `Object` in an `Object[]`.
msi::RegionPlan two_element_plan(const msi::Closure& member,
                                 const DexType* first,
                                 msi::Unpack first_unpack) {
  msi::ReturnArray array{.element = type::java_lang_Object(), .elements = {}};
  array.elements.push_back(
      {.value = {.reg = 1, .type = first}, .unpack = first_unpack});
  array.elements.push_back(
      {.value = {.reg = 2, .type = type::java_lang_Object()},
       .unpack = msi::Unpack::Plain});
  return msi::RegionPlan::make({&member}, std::move(array), nullptr);
}

msi::ClosureNetTerms terms_of(const msi::RegionPlan& plan) {
  return split_net_saving(
      msi::NetSavingInput{
          .split = msi::NetSavingInput::Region{.plan = plan},
          .dispatch = std::nullopt,
          .evicted = 100,
          .duplicated = 0,
          .return_sites = 1,
          .passed_args = 1,
          .passed_arg_registers = 1,
          .recreated_defs = 0,
      },
      msi::Config{}, /* host_compiled */ true);
}

// A one-class dex whose only method calls `Integer.valueOf`.
DexClasses budget_dex(std::string_view name) {
  auto* m =
      assembler::method_from_string(std::string("(method (public static) \"") +
                                    std::string(name) + R"(.f:(I)V"
    (
      (load-param v0)
      (invoke-static (v0) "Ljava/lang/Integer;.valueOf:(I)Ljava/lang/Integer;")
      (move-result-object v1)
      (return-void)
    )
  ))");
  ClassCreator cc(DexType::make_type(name));
  cc.set_super(type::java_lang_Object());
  cc.add_method(m);
  return DexClasses{cc.create()};
}

size_t method_refs_of(const DexClasses& dex) {
  UnorderedSet<DexMethodRef*> refs;
  for (auto* cls : dex) {
    cls->gather_methods(refs);
  }
  return refs.size();
}

UnorderedSet<const DexType*> type_refs_of(const DexClasses& dex) {
  UnorderedSet<const DexType*> refs;
  for (auto* cls : dex) {
    cls->gather_types(refs);
  }
  return refs;
}

// A `DexState` for `dex` that can take `type_slack` more type-refs, and
// `method_slack` more method-refs.
std::unique_ptr<msi::DexState> budget(DexClasses& dex,
                                      size_t type_slack,
                                      size_t method_slack) {
  Scope scope(dex.begin(), dex.end());
  init_classes::InitClassesWithSideEffects init_classes(
      scope, /* create_init_class_insns */ false);
  const size_t reserved_trefs = get_max_type_refs(/* min_sdk */ 0) -
                                (type_refs_of(dex).size() + type_slack);
  const size_t reserved_mrefs =
      kMaxMethodRefs - (method_refs_of(dex) + method_slack);
  return std::make_unique<msi::DexState>(
      /* min_sdk */ 0, init_classes, dex, reserved_trefs, reserved_mrefs);
}

} // namespace

// For each kind, the split boxes the value with its wrapper's `valueOf`, and
// the call block casts the boxed value to that wrapper and unboxes it with its
// `xxxValue`. A method that boxes its parameter and unboxes it again
// type-checks.
TEST_F(MethodSplitterRegionBoxedElementTest, BoxThenUnboxRoundTripsEachKind) {
  for (const auto* t : boxed_kinds()) {
    SCOPED_TRACE(show(t));
    const std::string sig = "(" + show(t) + ")" + show(t);
    auto* m =
        assembler::method_from_string("(method (public static) \"LBox" +
                                      show(t).substr(0, 1) + ";.f:" + sig + R"("
      (
        (load-param v0)
        (return v0)
      )
    ))");
    auto* code = m->get_code();
    code->build_cfg();
    auto& cfg = code->cfg();
    auto* entry = cfg.entry_block();
    cfg.split_block(
        entry->to_cfg_instruction_iterator(entry->get_first_insn()));
    const reg_t boxed = msi::emit_box(cfg, entry, 0, t);
    msi::emit_unbox(entry, boxed, 0, t);

    auto* wrapper = type::get_boxed_reference_type(t);
    EXPECT_EQ(
        opcodes_of(entry),
        (std::vector<IROpcode>{IOPCODE_LOAD_PARAM, OPCODE_INVOKE_STATIC,
                               OPCODE_MOVE_RESULT_OBJECT, OPCODE_CHECK_CAST,
                               IOPCODE_MOVE_RESULT_PSEUDO_OBJECT,
                               OPCODE_INVOKE_VIRTUAL, OPCODE_MOVE_RESULT}));
    std::vector<IRInstruction*> insns;
    for (const auto& mie : InstructionIterable(entry)) {
      insns.push_back(mie.insn);
    }
    EXPECT_EQ(insns[1]->get_method(),
              type::make_value_of_method_for_type(wrapper));
    EXPECT_EQ(insns[3]->get_type(), wrapper);
    EXPECT_EQ(insns[5]->get_method(),
              type::make_unboxing_method_for_type(wrapper));

    IRTypeChecker checker(m);
    checker.run();
    EXPECT_TRUE(checker.good()) << checker.what();
  }
}

// For each kind, what the net saving charges for boxing an element is the code
// boxing emits: in dex, the split's `valueOf` and `move-result-object` and the
// call block's `check-cast`, `xxxValue` and `move-result`; in the compiled
// host, the call block's part. The twin's element is an `Object`, which comes
// back as is and otherwise costs the same.
TEST_F(MethodSplitterRegionBoxedElementTest,
       ChargedCodeIsTheCodeBoxingEmitsForEachKind) {
  SwitchFixture f;
  const auto member = region_closure(f.case0, f.dflt);
  const auto plain = terms_of(
      two_element_plan(member, type::java_lang_Object(), msi::Unpack::Plain));
  for (const auto* t : boxed_kinds()) {
    SCOPED_TRACE(show(t));
    const auto boxed = terms_of(two_element_plan(member, t, msi::Unpack::Box));
    auto code = assembler::ircode_from_string("((return-void))");
    code->build_cfg();
    auto& cfg = code->cfg();
    auto* split_side = cfg.create_block();
    auto* host_side = cfg.create_block();
    const reg_t b = msi::emit_box(cfg, split_side, 0, t);
    msi::emit_unbox(host_side, b, 0, t);
    const auto split_units =
        static_cast<int64_t>(msi::dex_code_units(split_side));
    const auto host_units =
        static_cast<int64_t>(msi::dex_code_units(host_side));
    EXPECT_EQ(boxed.dex_added - plain.dex_added, split_units + host_units);
    EXPECT_EQ(boxed.added_ccuc - plain.added_ccuc, host_units);
  }
}

// The split's other method-refs count once, and not at all when the dex
// already has them. Here the dex calls `Integer.valueOf`, so a split that
// boxes and unboxes an `int`, listing `intValue` twice, adds its own ref and
// `intValue`. It fits exactly when the dex has two refs to spare, method-refs
// may take the last one, and it is refused with one to spare.
TEST_F(MethodSplitterRegionBoxedElementTest,
       MethodRefsAreDedupedAndMayFillTheLastSlot) {
  auto* integer = type::java_lang_Integer();
  const std::vector<DexMethodRef*> extra{
      type::make_value_of_method_for_type(integer),
      type::make_unboxing_method_for_type(integer),
      type::make_unboxing_method_for_type(integer)};
  auto dex = budget_dex("LBudgetMrefs;");
  auto fits = budget(dex, /* type_slack */ 100, /* method_slack */ 2);
  EXPECT_TRUE(msi::account_for_added_split_method({}, {}, extra, fits.get()));
  // The dex is now at the limit: not even a split with no other refs fits.
  EXPECT_FALSE(msi::account_for_added_split_method({}, {}, {}, fits.get()));
  auto tight = budget(dex, /* type_slack */ 100, /* method_slack */ 1);
  EXPECT_FALSE(msi::account_for_added_split_method({}, {}, extra, tight.get()));
}

// Each added method-ref charges the types it names, its prototype's included.
// Boxing a `char` calls `Character.valueOf:(C)` and `Character.charValue:()C`,
// so with an `Object[]` return the split adds three type-refs to a dex that
// names neither `char` nor `Character` nor `Object[]`. Four to spare admit
// it; three refuse it, since type-refs must stay below their limit.
TEST_F(MethodSplitterRegionBoxedElementTest,
       BoxedPrimitiveNamedOnlyByItsMethodRefsIsCharged) {
  auto* character = type::java_lang_Character();
  const std::vector<DexMethodRef*> extra{
      type::make_value_of_method_for_type(character),
      type::make_unboxing_method_for_type(character)};
  const std::vector<const DexType*> extra_types{
      type::make_array_type(type::java_lang_Object())};
  auto dex = budget_dex("LBudgetTrefs;");
  const auto present = type_refs_of(dex);
  ASSERT_FALSE(present.contains(type::_char()));
  ASSERT_FALSE(present.contains(character));
  ASSERT_FALSE(present.contains(extra_types.front()));
  auto fits = budget(dex, /* type_slack */ 4, /* method_slack */ 100);
  EXPECT_TRUE(
      msi::account_for_added_split_method({}, extra_types, extra, fits.get()));
  auto tight = budget(dex, /* type_slack */ 3, /* method_slack */ 100);
  EXPECT_FALSE(
      msi::account_for_added_split_method({}, extra_types, extra, tight.get()));
}

// A split refused for the refs its boxing adds charges nothing. With three
// method-refs and three type-refs to spare, a split boxing a `char` into an
// `Object[]` adds three type-refs (`C`, `Character`, `Object[]`), one too many.
// After it the whole budget is left: one boxing an `int` adds only `Object[]`,
// and two method-refs (its own and `intValue`; the dex already calls
// `Integer.valueOf`), so it fits, and the last method-ref takes a split with
// no other refs. With two method-refs to spare, the `char` split's three are
// too many, and two splits with no other refs still fit.
TEST_F(MethodSplitterRegionBoxedElementTest, RefusedBoxedSplitChargesNothing) {
  auto* character = type::java_lang_Character();
  auto* integer = type::java_lang_Integer();
  const std::vector<DexMethodRef*> char_refs{
      type::make_value_of_method_for_type(character),
      type::make_unboxing_method_for_type(character)};
  const std::vector<DexMethodRef*> int_refs{
      type::make_value_of_method_for_type(integer),
      type::make_unboxing_method_for_type(integer)};
  const std::vector<const DexType*> object_array{
      type::make_array_type(type::java_lang_Object())};
  auto dex = budget_dex("LBudgetRefusedBoxed;");

  auto types_short = budget(dex, /* type_slack */ 3, /* method_slack */ 3);
  EXPECT_FALSE(msi::account_for_added_split_method({}, object_array, char_refs,
                                                   types_short.get()));
  EXPECT_TRUE(msi::account_for_added_split_method({}, object_array, int_refs,
                                                  types_short.get()));
  EXPECT_TRUE(
      msi::account_for_added_split_method({}, {}, {}, types_short.get()));
  EXPECT_FALSE(
      msi::account_for_added_split_method({}, {}, {}, types_short.get()));

  auto methods_short = budget(dex, /* type_slack */ 100, /* method_slack */ 2);
  EXPECT_FALSE(msi::account_for_added_split_method({}, object_array, char_refs,
                                                   methods_short.get()));
  EXPECT_TRUE(
      msi::account_for_added_split_method({}, {}, {}, methods_short.get()));
  EXPECT_TRUE(
      msi::account_for_added_split_method({}, {}, {}, methods_short.get()));
  EXPECT_FALSE(
      msi::account_for_added_split_method({}, {}, {}, methods_short.get()));
}
