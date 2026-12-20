/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "DexVt.h"

#include <algorithm>
#include <climits>
#include <filesystem>
#include <fstream>
#include <gtest/gtest.h>
#include <iterator>
#include <json/reader.h>
#include <json/value.h>
#include <map>
#include <memory>
#include <set>
#include <sstream>
#include <string>
#include <vector>

#include "BaselineProfile.h"
#include "BlockOffsetSink.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexInstruction.h"
#include "DexOutput.h"
#include "DexStore.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "InstructionLowering.h"
#include "RedexTest.h"

namespace {

// A fixture location for the tests' input classes, which no test loads from
// disk: ClassCreator's default is the empty location of a class Redex creates.
const DexLocation* input_location() {
  return DexLocation::make_location("dex", "classes.dex");
}

DexClass* create_foo_class() {
  ClassCreator cc(DexType::make_type("LFoo;"), input_location());
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:()I"
      (
        (const v0 42)
        (return v0)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.baz:()V"
      (
        (return-void)
      )
    )
  )"));
  cc.add_field(DexField::make_field("LFoo;.counter:I")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC));
  return cc.create();
}

DexStoresVector make_stores(DexClass* cls) {
  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes({cls});
  stores.emplace_back(std::move(store));
  return stores;
}

ConfigFiles make_config() {
  std::istringstream ss(R"({"redex":{"passes":[]}})");
  Json::Value cfg;
  ss >> cfg;
  return ConfigFiles(cfg);
}

// Two static methods where `caller` invokes `callee`, so the override-resolved
// call graph records a real caller edge (exercises caller-set
// capture/interning).
DexClass* create_caller_class() {
  ClassCreator cc(DexType::make_type("LCallers;"), input_location());
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LCallers;.callee:()V"
      (
        (return-void)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LCallers;.caller:()V"
      (
        (invoke-static () "LCallers;.callee:()V")
        (return-void)
      )
    )
  )"));
  DexClass* cls = cc.create();
  // Mark `caller` a root so the complete call graph includes it (and hence the
  // caller->callee edge); synthetic test methods are otherwise unreachable,
  // which would leave the graph -- and every record's callers -- empty.
  for (auto* m : cls->get_dmethods()) {
    if (show(m).find("caller") != std::string::npos) {
      m->rstate.set_root();
    }
  }
  return cls;
}

// A class whose method carries SourceBlocks across a branch (entry /
// fallthrough / left / join), so capture records per-block anchors and, after
// lower+sync, emit can place block_offsets.
DexClass* create_sb_class() {
  ClassCreator cc(DexType::make_type("LSb;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LSb;.m:()V"
      (
        (.src_block "LSb;.m:()V" 1 (1.0 1.0))
        (const v0 0)
        (if-eqz v0 :left)
        (.src_block "LSb;.m:()V" 3 (1.0 1.0))
        (const v1 1)
        (goto :end)
        (:left)
        (.src_block "LSb;.m:()V" 2 (1.0 1.0))
        (const v1 2)
        (:end)
        (.src_block "LSb;.m:()V" 4 (1.0 1.0))
        (return-void)
      )
    )
  )"));
  // An INSTANCE method too: a non-static method's leading `this` load-param is
  // erase_and_dispose()d by instruction_lowering, so a block anchored on it has
  // no anchor left at sync. Params occupy the highest registers of the frame.
  //
  // The load-param MUST come before the SourceBlock, as it does in real code:
  // check_load_params() reads get_param_instructions(), the PREFIX of
  // fallthrough/load-param entries. A leading MFLOW_SOURCE_BLOCK empties that
  // prefix, so check_load_params returns early without erasing, the `this`
  // load-param is merely retyped in place by remove_opcode, its anchor survives
  // -- and this test is disarmed.
  cc.add_method(assembler::method_from_string(R"(
    (method (public) "LSb;.i:()V"
      (
        (load-param-object v2)
        (.src_block "LSb;.i:()V" 1 (1.0 1.0))
        (const v0 0)
        (if-eqz v0 :ileft)
        (.src_block "LSb;.i:()V" 3 (1.0 1.0))
        (const v1 1)
        (goto :iend)
        (:ileft)
        (.src_block "LSb;.i:()V" 2 (1.0 1.0))
        (const v1 2)
        (:iend)
        (.src_block "LSb;.i:()V" 4 (1.0 1.0))
        (return-void)
      )
    )
  )"));
  return cc.create();
}

// Three looping shapes plus a straight-line method:
//  - nested: an outer counted loop around an inner one;
//  - retry: returns to its header only through a catch handler, so the cycle
//    exists only via a throw edge;
//  - irreducible: a two-block cycle entered at both blocks;
//  - straight: no loop at all.
DexClass* create_loops_class() {
  ClassCreator cc(DexType::make_type("LLoops;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LLoops;.nested:(I)V"
      (
        (load-param v2)
        (const v0 0)
        (:outer)
        (if-ge v0 v2 :done)
        (const v1 0)
        (:inner)
        (if-ge v1 v2 :inner_done)
        (add-int/lit v1 v1 1)
        (goto :inner)
        (:inner_done)
        (add-int/lit v0 v0 1)
        (goto :outer)
        (:done)
        (return-void)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LLoops;.retry:()V"
      (
        (const v0 0)
        (:again)
        (.try_start t)
        (invoke-static () "LLoops;.straight:()V")
        (.try_end t)
        (return-void)
        (.catch (t))
        (add-int/lit v0 v0 1)
        (goto :again)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LLoops;.irreducible:(I)V"
      (
        (load-param v2)
        (if-eqz v2 :b)
        (:a)
        (add-int/lit v2 v2 1)
        (if-eqz v2 :end)
        (:b)
        (add-int/lit v2 v2 -1)
        (if-nez v2 :a)
        (:end)
        (return-void)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LLoops;.straight:()V"
      (
        (return-void)
      )
    )
  )"));
  return cc.create();
}

// Blocks per loop index, from a record's innermost-loop pairs.
std::map<uint32_t, size_t> blocks_per_loop(const dexvt::MethodRecord& rec) {
  std::map<uint32_t, size_t> out;
  for (const auto& [blk, loop] : rec.block_loop) {
    ++out[loop];
  }
  return out;
}

const DexMethod* find_method(DexClass* cls, const std::string& needle) {
  for (auto* m : cls->get_dmethods()) {
    if (show(m).find(needle) != std::string::npos) {
      return m;
    }
  }
  for (auto* m : cls->get_vmethods()) {
    if (show(m).find(needle) != std::string::npos) {
      return m;
    }
  }
  return nullptr;
}

// A switch whose cases are written in ascending key order. Building a CFG and
// linearizing it lays them out in descending order, so the method's code
// changes if it goes through such a round trip.
DexClass* create_round_trip_class() {
  ClassCreator cc(DexType::make_type("LFlip;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LFlip;.m:(I)V"
      (
        (load-param v1)
        (switch v1 (:c0 :c1 :c2))
        (return-void)

        (:c0 0)
        (invoke-static (v1) "LFoo;.f0:(I)V")
        (return-void)

        (:c1 1)
        (invoke-static (v1) "LFoo;.f1:(I)V")
        (return-void)

        (:c2 2)
        (invoke-static (v1) "LFoo;.f2:(I)V")
        (return-void)
      )
    )
  )"));
  return cc.create();
}

} // namespace

class DexVtTest : public RedexTest {};

// The pre-lowering capture produces a record with non-empty disassembly for
// every concrete method (P0.M3).
TEST_F(DexVtTest, capturesRecordsWithDisasm) {
  auto* cls = create_foo_class();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  EXPECT_EQ(exporter.num_captured(), 2u);

  UnorderedSet<uint32_t> ids;
  for (auto* m : cls->get_vmethods()) {
    const auto* rec = exporter.get_record(m);
    ASSERT_NE(rec, nullptr);
    EXPECT_FALSE(rec->disasm.empty());
    ids.insert(rec->id);
  }
  for (auto* m : cls->get_dmethods()) {
    const auto* rec = exporter.get_record(m);
    ASSERT_NE(rec, nullptr);
    EXPECT_FALSE(rec->disasm.empty());
    ids.insert(rec->id);
  }
  // Ids are unique across the captured methods.
  EXPECT_EQ(ids.size(), 2u);
}

TEST_F(DexVtTest, capturesForcedBaselineHot) {
  auto* cls = create_foo_class();
  auto stores = make_stores(cls);
  std::istringstream ss(R"({
    "redex": {"passes": []},
    "baseline_profile": {
      "default": {"use_final_redex_generated_profile": true}
    }
  })");
  Json::Value cfg;
  ss >> cfg;
  ConfigFiles conf(cfg);
  conf.parse_global_config();
  auto* method = cls->get_dmethods().front();
  method->rstate.set_force_hot_in_baseline_profile();
  method->rstate.set_force_startup_in_baseline_profile();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  const auto* rec = exporter.get_record(method);
  ASSERT_NE(rec, nullptr);
  EXPECT_TRUE(rec->baseline_hot);
  EXPECT_TRUE(rec->baseline_startup);
  EXPECT_FALSE(rec->baseline_post_startup);
}

// The disassembly must be reproducible: byte-identical across independent
// captures and free of the live MethodItemEntry heap pointer that redex's
// show(cfg) embeds on every line ("[0x..]"), which would make the artifact
// non-deterministic and non-diffable. Guards render_disasm (P0).
TEST_F(DexVtTest, disasmIsDeterministicAndPointerFree) {
  auto* cls = create_foo_class();
  auto stores = make_stores(cls);

  auto conf1 = make_config();
  dexvt::Exporter e1;
  e1.capture_pre_lowering(stores, conf1, baseline_profiles::Dex2oatModel{});

  auto conf2 = make_config();
  dexvt::Exporter e2;
  e2.capture_pre_lowering(stores, conf2, baseline_profiles::Dex2oatModel{});

  for (auto* m : cls->get_vmethods()) {
    const auto* r1 = e1.get_record(m);
    const auto* r2 = e2.get_record(m);
    ASSERT_NE(r1, nullptr);
    ASSERT_NE(r2, nullptr);
    EXPECT_EQ(r1->disasm, r2->disasm); // reproducible across runs
    EXPECT_EQ(r1->disasm.find("0x"), std::string::npos); // no heap pointers
    EXPECT_NE(r1->disasm.find("B0"), std::string::npos); // block-structured
  }
}

// Fields are captured as their own records, in the id space after methods.
// create_foo_class has one static field.
TEST_F(DexVtTest, capturesFields) {
  auto* cls = create_foo_class();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  EXPECT_EQ(exporter.num_captured(), 2u); // methods unaffected by the field
  EXPECT_EQ(exporter.num_fields(), 1u);
}

// enhanced_dex_stats_t::operator+= must merge method_size (not only
// class_size), otherwise the accumulated output_totals.method_size stays empty
// and the dexvt size join produces nothing. Guards the load-bearing merge.
TEST_F(DexVtTest, mergesMethodSizesInStats) {
  auto* cls = create_foo_class();
  auto vmethods = cls->get_vmethods();
  auto dmethods = cls->get_dmethods();
  ASSERT_FALSE(vmethods.empty());
  ASSERT_FALSE(dmethods.empty());

  enhanced_dex_stats_t a;
  a.method_size[vmethods[0]] = 10;
  a.method_insns_size[vmethods[0]] = 1;
  enhanced_dex_stats_t b;
  b.method_size[dmethods[0]] = 20;
  b.method_insns_size[dmethods[0]] = 2;

  a += b;

  EXPECT_EQ(a.method_size.size(), 2u);
  EXPECT_EQ(a.method_size.at(vmethods[0]), 10u);
  EXPECT_EQ(a.method_size.at(dmethods[0]), 20u);
  EXPECT_EQ(a.method_insns_size.size(), 2u);
  EXPECT_EQ(a.method_insns_size.at(vmethods[0]), 1u);
  EXPECT_EQ(a.method_insns_size.at(dmethods[0]), 2u);
}

// The override-resolved call graph populates MethodRecord::callers -- the data
// that feeds caller-set interning. `caller` must appear among `callee`'s
// callers.
TEST_F(DexVtTest, capturesCallGraphCallers) {
  auto* cls = create_caller_class();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  const DexMethod* callee = find_method(cls, "callee");
  const DexMethod* caller = find_method(cls, "caller");
  ASSERT_NE(callee, nullptr);
  ASSERT_NE(caller, nullptr);
  const auto* callee_rec = exporter.get_record(callee);
  const auto* caller_rec = exporter.get_record(caller);
  ASSERT_NE(callee_rec, nullptr);
  ASSERT_NE(caller_rec, nullptr);
  ASSERT_NE(callee_rec->callers, nullptr);
  EXPECT_NE(std::find(callee_rec->callers->begin(), callee_rec->callers->end(),
                      caller_rec->id),
            callee_rec->callers->end());
}

// emit() writes schema_version 10, references caller-sets by a `caller_set`
// int, resolves each set through the redex-dexvt.callersets.tsv sidecar, emits
// kind:"class" inheritance records (v5), and omits the loop fields on
// methods without loops (v9).
// Methods with the same callers share one caller list.
TEST_F(DexVtTest, capturesSharedCallerListsOnce) {
  ClassCreator cc(DexType::make_type("LSharedCallers;"));
  cc.set_super(type::java_lang_Object());
  for (const char* callee : {"first", "second"}) {
    cc.add_method(assembler::method_from_string(
        std::string(R"((method (public static) "LSharedCallers;.)") + callee +
        R"(:()V" ((return-void))))"));
  }
  auto* caller = assembler::method_from_string(R"(
    (method (public static) "LSharedCallers;.caller:()V"
      (
        (invoke-static () "LSharedCallers;.first:()V")
        (invoke-static () "LSharedCallers;.second:()V")
        (return-void)
      )
    )
  )");
  caller->rstate.set_root();
  cc.add_method(caller);
  auto* cls = cc.create();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  const auto* first = exporter.get_record(find_method(cls, "first"));
  const auto* second = exporter.get_record(find_method(cls, "second"));
  ASSERT_NE(first, nullptr);
  ASSERT_NE(second, nullptr);
  ASSERT_NE(first->callers, nullptr);
  EXPECT_EQ(first->callers, second->callers);
  EXPECT_EQ(*first->callers,
            std::vector<uint32_t>{exporter.get_record(caller)->id});
}

TEST_F(DexVtTest, emitInternsCallerSets) {
  auto* cls = create_caller_class();
  auto stores = make_stores(cls);
  auto conf = make_config();

  namespace fs = std::filesystem;
  auto tmp = redex::make_tmp_dir("dexvt_emit_intern%%%%%%%%");
  fs::path dir(tmp.path);
  conf.set_outdir(tmp.path);

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals);

  std::ifstream nd((dir / "meta" / "redex-dexvt.ndjson").string());
  ASSERT_TRUE(nd.is_open());
  std::string line;
  ASSERT_TRUE(static_cast<bool>(std::getline(nd, line)));
  Json::Value manifest;
  ASSERT_TRUE(Json::Reader().parse(line, manifest));
  EXPECT_EQ(manifest["schema_version"].asInt(), 11);
  // No method_to_id was passed, so there is no line map key to record.
  EXPECT_FALSE(manifest.isMember("dex_signatures"));
  EXPECT_GE(manifest["callerset_count"].asUInt(), 1u);
  EXPECT_GE(manifest["class_count"].asUInt(), 1u);

  int caller_set = -1;
  bool saw_class = false;
  while (std::getline(nd, line)) {
    Json::Value r;
    ASSERT_TRUE(Json::Reader().parse(line, r));
    EXPECT_FALSE(r.isMember("callers")); // callers are interned, not inlined
    EXPECT_FALSE(r.isMember("loops")); // no loops in this class
    EXPECT_FALSE(r.isMember("block_loop"));
    EXPECT_FALSE(r.isMember("dex_method_idx"));
    if (r.isMember("caller_set")) {
      caller_set = r["caller_set"].asInt();
    }
    if (r.isMember("kind") && r["kind"].asString() == "class") {
      saw_class = true; // v5 emits kind:"class" inheritance records
    }
  }
  ASSERT_GE(caller_set, 0);
  EXPECT_TRUE(saw_class);

  std::ifstream cs((dir / "meta" / "redex-dexvt.callersets.tsv").string());
  ASSERT_TRUE(cs.is_open());
  bool found = false;
  while (std::getline(cs, line)) {
    auto tab = line.find('\t');
    ASSERT_NE(tab, std::string::npos);
    if (std::stoi(line.substr(0, tab)) == caller_set) {
      EXPECT_FALSE(line.substr(tab + 1).empty()); // >=1 caller id
      found = true;
    }
  }
  EXPECT_TRUE(found);
}

namespace {
// Reads the emitted NDJSON: the manifest, and every method record by its
// obfuscated name.
std::pair<Json::Value, std::map<std::string, Json::Value>> read_emitted(
    const std::string& outdir) {
  std::ifstream nd(
      (std::filesystem::path(outdir) / "meta" / "redex-dexvt.ndjson").string());
  std::string line;
  Json::Value manifest;
  std::map<std::string, Json::Value> methods;
  if (std::getline(nd, line)) {
    Json::Reader().parse(line, manifest);
  }
  while (std::getline(nd, line)) {
    Json::Value r;
    Json::Reader().parse(line, r);
    if (r["kind"].asString() == "method") {
      methods[r["obfuscated_name"].asString()] = r;
    }
  }
  return {manifest, methods};
}
} // namespace

// The line maps file a method under DexOutput's method_to_id key,
// (method index << 32) | dex signature. emit() splits it into a per-method
// `dex_method_idx` and one manifest signature per dex tag; methods absent from
// the map get no index.
TEST_F(DexVtTest, emitsLineMapKeyHalves) {
  auto* cls = create_caller_class();
  auto stores = make_stores(cls);
  auto conf = make_config();
  auto tmp = redex::make_tmp_dir("dexvt_emit_key%%%%%%%%");
  conf.set_outdir(tmp.path);

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  auto* callee = const_cast<DexMethod*>(find_method(cls, "LCallers;.callee"));
  ASSERT_NE(callee, nullptr);
  UnorderedMap<DexMethod*, uint64_t> method_to_id;
  method_to_id.emplace(callee, (uint64_t{7} << 32) | 0xfeedbeefu);
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals, &method_to_id);

  auto [manifest, methods] = read_emitted(tmp.path);
  const auto& dex = methods.at(show(callee))["dex"].asString();
  ASSERT_FALSE(dex.empty());
  EXPECT_EQ(manifest["dex_signatures"][dex].asUInt(), 0xfeedbeefu);
  EXPECT_EQ(manifest["dex_signatures"].size(), 1u);
  EXPECT_EQ(methods.at(show(callee))["dex_method_idx"].asUInt(), 7u);
  const auto* caller = find_method(cls, "LCallers;.caller");
  ASSERT_NE(caller, nullptr);
  EXPECT_FALSE(methods.at(show(caller)).isMember("dex_method_idx"));
}

// A method DexOutput sized gets its encoded instruction count beside its code
// item size; one it did not size gets neither.
TEST_F(DexVtTest, emitsInstructionCountBesideCodeItemSize) {
  auto* cls = create_caller_class();
  auto stores = make_stores(cls);
  auto conf = make_config();
  auto tmp = redex::make_tmp_dir("dexvt_emit_insns%%%%%%%%");
  conf.set_outdir(tmp.path);

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  const auto* callee = find_method(cls, "LCallers;.callee");
  const auto* caller = find_method(cls, "LCallers;.caller");
  ASSERT_NE(callee, nullptr);
  ASSERT_NE(caller, nullptr);
  enhanced_dex_stats_t totals;
  totals.method_size[callee] = 18;
  totals.method_insns_size[callee] = 1;
  exporter.emit(conf, totals);

  auto [manifest, methods] = read_emitted(tmp.path);
  EXPECT_EQ(manifest["schema_version"].asInt(), 11);
  EXPECT_EQ(methods.at(show(callee))["code_item_size"].asUInt(), 18u);
  EXPECT_EQ(methods.at(show(callee))["dex_insns_size"].asUInt(), 1u);
  EXPECT_FALSE(methods.at(show(caller)).isMember("code_item_size"));
  EXPECT_FALSE(methods.at(show(caller)).isMember("dex_insns_size"));
}

// Every method of one dex has the same signature. If they disagree, emit()
// records no signature for that dex, so the read side builds no key for its
// methods rather than a wrong one; the indexes are still written.
TEST_F(DexVtTest, dropsSignatureOfDexWithConflictingKeys) {
  auto* cls = create_caller_class();
  auto stores = make_stores(cls);
  auto conf = make_config();
  auto tmp = redex::make_tmp_dir("dexvt_emit_key_conflict%%%%%%%%");
  conf.set_outdir(tmp.path);

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  auto* callee = const_cast<DexMethod*>(find_method(cls, "LCallers;.callee"));
  auto* caller = const_cast<DexMethod*>(find_method(cls, "LCallers;.caller"));
  ASSERT_NE(callee, nullptr);
  ASSERT_NE(caller, nullptr);
  UnorderedMap<DexMethod*, uint64_t> method_to_id;
  method_to_id.emplace(callee, (uint64_t{1} << 32) | 0x11111111u);
  method_to_id.emplace(caller, (uint64_t{2} << 32) | 0x22222222u);
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals, &method_to_id);

  auto [manifest, methods] = read_emitted(tmp.path);
  EXPECT_FALSE(manifest.isMember("dex_signatures"));
  EXPECT_EQ(methods.at(show(callee))["dex_method_idx"].asUInt(), 1u);
  EXPECT_EQ(methods.at(show(caller))["dex_method_idx"].asUInt(), 2u);
}

// Dex strings are MUTF-8: a supplementary char (here U+1F9D9) is a surrogate
// pair (CESU-8), which is invalid UTF-8 -- the raw bytes would be mangled to
// U+FFFD by the NDJSON writer. render_disasm must decode CONST_STRING operands
// to proper UTF-8.
TEST_F(DexVtTest, disasmDecodesMutf8Strings) {
  const std::string mutf8 = "\xED\xA0\xBE\xED\xB7\x99"; // CESU-8 of U+1F9D9
  const std::string utf8 = "\xF0\x9F\xA7\x99"; // proper UTF-8 of U+1F9D9

  ClassCreator cc(DexType::make_type("LEmoji;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(
      "(method (public static) \"LEmoji;.s:()V\" ("
      "(const-string \"" +
      mutf8 +
      "\") "
      "(move-result-pseudo-object v0) "
      "(return-void)))"));
  auto* cls = cc.create();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  const DexMethod* m = find_method(cls, "LEmoji;.s");
  ASSERT_NE(m, nullptr);
  const auto* rec = exporter.get_record(m);
  ASSERT_NE(rec, nullptr);
  EXPECT_NE(rec->disasm.find(utf8), std::string::npos); // decoded to real UTF-8
  EXPECT_EQ(rec->disasm.find("\xED\xA0"),
            std::string::npos); // no raw surrogate bytes
  EXPECT_EQ(rec->disasm.find("\xEF\xBF\xBD"), std::string::npos); // no U+FFFD
}

// emit() places per-block shipped-DEX offsets by resolving each block's
// pre-lowering first-MethodItemEntry anchor against the code-unit offsets the
// BlockOffsetSink records during IRCode::sync -- for EVERY block, not only
// source-blocked ones. Drives the real capture -> lower -> sync -> emit order
// in-process (a plain capture+emit never syncs, so the sink stays empty),
// exercising the anchor's survival across lowering.
TEST_F(DexVtTest, emitsBlockOffsets) {
  block_offset_sink::clear();
  auto* cls = create_sb_class();
  auto stores = make_stores(cls);
  auto conf = make_config();

  namespace fs = std::filesystem;
  auto tmp = redex::make_tmp_dir("dexvt_block_offsets%%%%%%%%");
  fs::path dir(tmp.path);
  conf.set_outdir(tmp.path);

  dexvt::Exporter exporter;
  // Records anchors and enables the sink.
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  instruction_lowering::run(stores); // IR -> dex opcodes (SourceBlocks survive)
  // Drive sync so the sink records each SourceBlock's final code-unit offset
  // (the real backend does this inside DexOutput::generate_code_items).
  for (auto* m : cls->get_all_methods()) {
    if (m->get_code() != nullptr) {
      m->get_code()->sync(m);
    }
  }
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals);

  std::ifstream nd((dir / "meta" / "redex-dexvt.ndjson").string());
  ASSERT_TRUE(nd.is_open());
  std::string line;
  Json::Value method_rec;
  bool found = false;
  bool saw_instance_method = false;
  std::map<std::string, unsigned> min_cu_by_method;
  while (std::getline(nd, line)) {
    Json::Value r;
    ASSERT_TRUE(Json::Reader().parse(line, r));
    if (r["kind"] == "method" && r.isMember("block_offsets")) {
      method_rec = r;
      found = true;
      const std::string name = r["obfuscated_name"].asString();
      if (name.find("LSb;.i:") != std::string::npos) {
        saw_instance_method = true;
      }
      unsigned lo = UINT_MAX;
      for (const auto& pair : r["block_offsets"]) {
        lo = std::min(lo, pair[1u].asUInt());
      }
      min_cu_by_method[name] = lo;
    }
  }
  ASSERT_TRUE(found);

  const Json::Value& bo = method_rec["block_offsets"];
  ASSERT_TRUE(bo.isArray());
  ASSERT_GT(bo.size(), 0u);
  std::vector<unsigned> off_blks;
  unsigned prev_cu = 0;
  for (const auto& pair : bo) {
    ASSERT_EQ(pair.size(), 2u); // [blk, start_cu]
    off_blks.push_back(pair[0u].asUInt());
    // Emitted ascending by (start_cu, blk) to match the read side.
    EXPECT_GE(pair[1u].asUInt(), prev_cu);
    prev_cu = pair[1u].asUInt();
  }
  // Every block that carries hotness must be addressable via block_offsets --
  // and, since v8 anchors every block, so must non-source-blocked blocks, so
  // the offset set is a superset of the (source-blocked) hot set.
  ASSERT_TRUE(method_rec["blocks"].isMember("blk"));
  for (const auto& b : method_rec["blocks"]["blk"]) {
    EXPECT_NE(std::find(off_blks.begin(), off_blks.end(), b.asUInt()),
              off_blks.end())
        << "hot block " << b.asUInt() << " missing from block_offsets";
  }

  // The ENTRY block must be anchored at code-unit 0 for EVERY method that has
  // offsets at all -- static and instance alike. This DOES reproduce the
  // entry-block loss end to end: revert the load-param skip in DexVt.cpp and
  // `LSb;.i:()V` loses its blk-0 row.
  EXPECT_TRUE(saw_instance_method)
      << "fixture must cover an instance method (the regressing case)";
  for (const auto& [name, min_cu] : min_cu_by_method) {
    EXPECT_EQ(min_cu, 0u) << name << ": lowest block_offsets start_cu is "
                          << min_cu << ", so the entry block has no offset";
  }
  block_offset_sink::clear();
}

// Exports `method_body` the way redex_backend does -- optionally
// instruction_lowering::normalize_cfg (lower_with_cfg), the dexvt capture,
// instruction lowering, sync, emit -- and checks that every goto / if-* target
// in the emitted DEX is a recorded block start, which is what `dexvt
// check-anchors` gates publishing on. Returns the emitted instructions.
namespace {

struct EmittedInsn {
  DexOpcode op;
  int32_t offset; // branch offset in code units; 0 for a non-branch
};

std::vector<EmittedInsn> export_and_check_branch_targets(
    const std::string& cls_name,
    const std::string& method_body,
    bool normalize) {
  block_offset_sink::clear();
  ClassCreator cc(DexType::make_type(cls_name));
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(method_body));
  auto* cls = cc.create();
  auto stores = make_stores(cls);
  auto conf = make_config();
  auto tmp = redex::make_tmp_dir("dexvt_branch_targets%%%%%%%%");
  conf.set_outdir(tmp.path);

  if (normalize) {
    instruction_lowering::normalize_cfg(stores);
  }
  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  instruction_lowering::run(stores);
  std::unique_ptr<DexCode> dex;
  for (auto* m : cls->get_all_methods()) {
    dex = m->get_code()->sync(m);
  }
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals);

  std::set<unsigned> starts;
  std::ifstream nd(
      (std::filesystem::path(tmp.path) / "meta" / "redex-dexvt.ndjson")
          .string());
  EXPECT_TRUE(nd.is_open());
  std::string line;
  while (std::getline(nd, line)) {
    Json::Value r;
    EXPECT_TRUE(Json::Reader().parse(line, r));
    if (r["kind"] == "method" && r.isMember("block_offsets")) {
      for (const auto& pair : r["block_offsets"]) {
        starts.insert(pair[1u].asUInt());
      }
    }
  }

  std::vector<EmittedInsn> emitted;
  unsigned addr = 0;
  for (auto* insn : dex->get_instructions()) {
    const auto op = insn->opcode();
    const bool is_branch =
        dex_opcode::is_goto(op) || dex_opcode::is_conditional_branch(op);
    if (is_branch) {
      const auto target =
          static_cast<unsigned>(static_cast<int32_t>(addr) + insn->offset());
      EXPECT_TRUE(starts.count(target) != 0)
          << "normalize_cfg=" << normalize << ": " << SHOW(insn) << " at "
          << addr << " targets " << target
          << ", which is no recorded block start";
    }
    emitted.push_back({op, is_branch ? insn->offset() : 0});
    addr += insn->size();
  }
  block_offset_sink::clear();
  return emitted;
}

} // namespace

// A block that branches to itself ships as `nop; if-nez -1`: DEX cannot encode
// a zero branch offset, so IRCode::sync inserts the nop in front of the branch.
// Both branches into the block land on the nop, so the block's start must be
// the nop, not the branch.
TEST_F(DexVtTest, selfBranchingBlockStartsAtTheNopSyncInserts) {
  for (bool normalize : {false, true}) {
    const std::string cls = normalize ? "LSelfCfg;" : "LSelf;";
    auto insns = export_and_check_branch_targets(
        cls,
        "(method (public static) \"" + cls +
            R"(.m:(Ljava/lang/Object;Ljava/lang/Object;)V"
              (
                (load-param-object v1)
                (load-param-object v2)
                (if-eqz v1 :spin)
                (return-void)
                (:spin)
                (if-nez v2 :spin)
                (return-void)
              )
            ))",
        normalize);
    bool saw_nop_before_self_branch = false;
    for (size_t i = 0; i + 1 < insns.size(); ++i) {
      saw_nop_before_self_branch |= insns[i].op == DOPCODE_NOP &&
                                    insns[i + 1].op == DOPCODE_IF_NEZ &&
                                    insns[i + 1].offset == -1;
    }
    EXPECT_TRUE(saw_nop_before_self_branch)
        << "normalize_cfg=" << normalize
        << ": fixture did not produce `nop; if-nez -1`";
  }
}

// An empty loop (`while (true) {}`) is a block with no IR instruction: the CFG
// turns its goto into an edge. It still ships as code -- `nop; goto -1`, the
// nop because DEX cannot encode a zero branch offset -- so it must be a block
// start, and branches into it land on the nop.
TEST_F(DexVtTest, emptyLoopBlockStartsAtTheNopSyncInserts) {
  for (bool normalize : {false, true}) {
    const std::string cls = normalize ? "LSpinCfg;" : "LSpin;";
    auto insns =
        export_and_check_branch_targets(cls,
                                        "(method (public static) \"" + cls +
                                            R"(.m:(Ljava/lang/Object;)V"
              (
                (load-param-object v1)
                (if-eqz v1 :spin)
                (return-void)
                (:spin)
                (goto :spin)
              )
            ))",
                                        normalize);
    bool saw_nop_before_self_goto = false;
    for (size_t i = 0; i + 1 < insns.size(); ++i) {
      saw_nop_before_self_goto |= insns[i].op == DOPCODE_NOP &&
                                  insns[i + 1].op == DOPCODE_GOTO &&
                                  insns[i + 1].offset == -1;
    }
    EXPECT_TRUE(saw_nop_before_self_goto)
        << "normalize_cfg=" << normalize
        << ": fixture did not produce `nop; goto -1`";
  }
}

// An if-* whose target is out of 16-bit range ships as
// `if-<inverted> skip; goto/32 target`, with the inverted if-* inserted in
// front. When that if-* leads a block something branches to, the block starts
// at the inverted if-*.
TEST_F(DexVtTest, blockLedByALongConditionalBranchStartsAtItsFirstInstruction) {
  for (bool normalize : {false, true}) {
    const std::string cls = normalize ? "LLongCfg;" : "LLong;";
    std::string body = "(method (public static) \"" + cls + R"(.m:(I)V"
      (
        (load-param v1)
        (const v0 1)
        (:back)
        (if-eqz v0 :far)
    )";
    // Each `const v0 <32-bit literal>` is 3 code units; 12000 of them put
    // `:far` beyond the 32767 code units an if-* can reach.
    for (int i = 0; i < 12000; ++i) {
      body += "(const v0 305419896)\n";
    }
    body += R"(
        (return-void)
        (:far)
        (if-nez v1 :back)
        (return-void)
      )
    ))";
    auto insns = export_and_check_branch_targets(cls, body, normalize);
    EXPECT_TRUE(std::any_of(
        insns.begin(), insns.end(),
        [](const auto& insn) { return insn.op == DOPCODE_GOTO_32; }))
        << "normalize_cfg=" << normalize << ": fixture did not need a goto/32";
  }
}

// Capturing must not touch the code it describes: a CFG round trip lays out
// the switch cases of a method like this one in another order, which would
// ship only in builds that emit dexvt.
TEST_F(DexVtTest, captureLeavesCodeUntouched) {
  auto* cls = create_round_trip_class();
  auto* code = cls->get_dmethods().front()->get_code();
  const auto before = assembler::to_string(code);

  // The fixture is armed: a bare round trip does change its layout.
  {
    IRCode probe(*code);
    probe.build_cfg();
    probe.clear_cfg();
    ASSERT_NE(assembler::to_string(&probe), before);
  }

  auto stores = make_stores(cls);
  auto conf = make_config();
  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  EXPECT_EQ(assembler::to_string(code), before);
  EXPECT_FALSE(code->cfg_built());
  block_offset_sink::clear();
}

// The outer loop encloses the inner one: the outer is listed first with no
// parent, the inner names it as parent, and each looping block maps to its
// INNERMOST loop -- the two inner blocks to the inner loop, the outer header,
// the inner loop's preheader and the outer latch to the outer loop.
TEST_F(DexVtTest, capturesNestedLoops) {
  auto* cls = create_loops_class();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  const auto* rec = exporter.get_record(find_method(cls, "LLoops;.nested"));
  ASSERT_NE(rec, nullptr);
  ASSERT_EQ(rec->loops.size(), 2u) << rec->disasm;
  EXPECT_EQ(rec->loops[0].parent, -1);
  EXPECT_EQ(rec->loops[1].parent, 0);
  EXPECT_NE(rec->loops[0].header_blk, rec->loops[1].header_blk);
  auto per_loop = blocks_per_loop(*rec);
  EXPECT_EQ(per_loop[0], 3u) << rec->disasm;
  EXPECT_EQ(per_loop[1], 2u) << rec->disasm;
  // Each header is a block of its own loop, not of a deeper one.
  for (uint32_t i = 0; i < rec->loops.size(); ++i) {
    auto it = std::find_if(
        rec->block_loop.begin(), rec->block_loop.end(),
        [&](const auto& p) { return p.first == rec->loops[i].header_blk; });
    ASSERT_NE(it, rec->block_loop.end());
    EXPECT_EQ(it->second, i);
  }
  EXPECT_TRUE(std::is_sorted(rec->block_loop.begin(), rec->block_loop.end()));
}

// A retry loop cycles only through the throw edge into its catch handler. It
// re-executes code, so it is a loop -- the same answer SyntheticBlockCountsPass
// gets from LoopInfo.
TEST_F(DexVtTest, capturesLoopThroughThrowEdge) {
  auto* cls = create_loops_class();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  const auto* rec = exporter.get_record(find_method(cls, "LLoops;.retry"));
  ASSERT_NE(rec, nullptr);
  ASSERT_EQ(rec->loops.size(), 1u) << rec->disasm;
  EXPECT_EQ(rec->loops[0].parent, -1);
  EXPECT_NE(rec->disasm.find("throw"), std::string::npos) << rec->disasm;
}

// A cycle entered at two blocks has no dominating header. LoopInfo still
// reports it as one loop, so dexvt does too.
TEST_F(DexVtTest, capturesIrreducibleCycleAsOneLoop) {
  auto* cls = create_loops_class();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  const auto* rec =
      exporter.get_record(find_method(cls, "LLoops;.irreducible"));
  ASSERT_NE(rec, nullptr);
  ASSERT_EQ(rec->loops.size(), 1u) << rec->disasm;
  EXPECT_EQ(blocks_per_loop(*rec)[0], 2u) << rec->disasm;
}

TEST_F(DexVtTest, straightLineMethodHasNoLoops) {
  auto* cls = create_loops_class();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  const auto* rec = exporter.get_record(find_method(cls, "LLoops;.straight"));
  ASSERT_NE(rec, nullptr);
  EXPECT_TRUE(rec->loops.empty());
  EXPECT_TRUE(rec->block_loop.empty());
}

// Two independent captures record identical loops, and emit() writes them in
// the columnar shape: `loops.header` / `loops.parent` (null for an outermost
// loop) and `block_loop` pairs, matching the record.
TEST_F(DexVtTest, emitsLoopsDeterministically) {
  auto* cls = create_loops_class();
  auto stores = make_stores(cls);

  auto conf1 = make_config();
  dexvt::Exporter e1;
  e1.capture_pre_lowering(stores, conf1, baseline_profiles::Dex2oatModel{});
  auto conf2 = make_config();
  dexvt::Exporter e2;
  e2.capture_pre_lowering(stores, conf2, baseline_profiles::Dex2oatModel{});
  for (auto* m : cls->get_all_methods()) {
    const auto* r1 = e1.get_record(m);
    const auto* r2 = e2.get_record(m);
    ASSERT_NE(r1, nullptr);
    ASSERT_NE(r2, nullptr);
    ASSERT_EQ(r1->loops.size(), r2->loops.size());
    for (size_t i = 0; i < r1->loops.size(); ++i) {
      EXPECT_EQ(r1->loops[i].header_blk, r2->loops[i].header_blk);
      EXPECT_EQ(r1->loops[i].parent, r2->loops[i].parent);
    }
    EXPECT_EQ(r1->block_loop, r2->block_loop);
  }

  namespace fs = std::filesystem;
  auto tmp = redex::make_tmp_dir("dexvt_emit_loops%%%%%%%%");
  fs::path dir(tmp.path);
  conf1.set_outdir(tmp.path);
  enhanced_dex_stats_t totals;
  e1.emit(conf1, totals);

  const auto* nested = e1.get_record(find_method(cls, "LLoops;.nested"));
  ASSERT_NE(nested, nullptr);
  std::ifstream nd((dir / "meta" / "redex-dexvt.ndjson").string());
  ASSERT_TRUE(nd.is_open());
  std::string line;
  bool found = false;
  while (std::getline(nd, line)) {
    Json::Value r;
    ASSERT_TRUE(Json::Reader().parse(line, r));
    if (r["obfuscated_name"].asString().find("LLoops;.nested:") ==
        std::string::npos) {
      continue;
    }
    found = true;
    const Json::Value& header = r["loops"]["header"];
    const Json::Value& parent = r["loops"]["parent"];
    ASSERT_EQ(header.size(), nested->loops.size());
    ASSERT_EQ(parent.size(), nested->loops.size());
    EXPECT_TRUE(parent[0u].isNull());
    EXPECT_EQ(parent[1u].asInt(), 0);
    for (Json::ArrayIndex i = 0; i < header.size(); ++i) {
      EXPECT_EQ(header[i].asUInt(), nested->loops[i].header_blk);
    }
    const Json::Value& bl = r["block_loop"];
    ASSERT_EQ(bl.size(), nested->block_loop.size());
    for (Json::ArrayIndex i = 0; i < bl.size(); ++i) {
      EXPECT_EQ(bl[i][0u].asUInt(), nested->block_loop[i].first);
      EXPECT_EQ(bl[i][1u].asUInt(), nested->block_loop[i].second);
    }
  }
  EXPECT_TRUE(found);
}

namespace {
// `(:H<l>) if-ge -> exit; <body>; inc; goto H<l>; (:X<l>)` with counter v<reg>.
std::string counted_loop(const std::string& label,
                         int reg,
                         const std::string& body) {
  const std::string v = "v" + std::to_string(reg);
  return "(const " + v + " 0)(:H" + label + ")(if-ge " + v + " v15 :X" + label +
         ")" + body + "(add-int/lit " + v + " " + v + " 1)(goto :H" + label +
         ")(:X" + label + ")";
}
} // namespace

// A root loop holding two loops that each hold two loops: seven loops, depths
// 1/2/2/3/3/3/3, each depth-3 loop parented by its own depth-2 loop, and every
// parent listed before its children. Many identical methods give hash order
// every chance to differ (as it does under -c redex.perturb_unordered=true).
TEST_F(DexVtTest, nestsSiblingLoopsUnderTheirOwnParent) {
  ClassCreator cc(DexType::make_type("LSiblings;"));
  cc.set_super(type::java_lang_Object());
  const std::string a = counted_loop(
      "A", 1, counted_loop("a1", 2, "") + counted_loop("a2", 2, ""));
  const std::string b = counted_loop(
      "B", 1, counted_loop("b1", 2, "") + counted_loop("b2", 2, ""));
  constexpr int kMethods = 200;
  for (int i = 0; i < kMethods; ++i) {
    cc.add_method(assembler::method_from_string(
        "(method (public static) \"LSiblings;.m" + std::to_string(i) +
        ":(I)V\" ((load-param v15)" + counted_loop("R", 0, a + b) +
        "(return-void)))"));
  }
  auto* cls = cc.create();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  for (auto* m : cls->get_all_methods()) {
    const auto* rec = exporter.get_record(m);
    ASSERT_NE(rec, nullptr);
    ASSERT_EQ(rec->loops.size(), 7u) << rec->disasm;
    std::vector<int> depth(rec->loops.size());
    std::map<int, int> per_depth;
    for (size_t i = 0; i < rec->loops.size(); ++i) {
      const int parent = rec->loops[i].parent;
      ASSERT_LT(parent, static_cast<int>(i)) << "parent must precede child";
      depth[i] = parent < 0 ? 1 : depth[parent] + 1;
      ++per_depth[depth[i]];
    }
    EXPECT_EQ(per_depth, (std::map<int, int>{{1, 1}, {2, 2}, {3, 4}}))
        << show(m);
    // The root and each depth-2 loop have exactly two children; leaves none.
    std::map<int, int> children;
    for (const auto& loop : rec->loops) {
      if (loop.parent >= 0) {
        ++children[loop.parent];
      }
    }
    for (size_t i = 0; i < rec->loops.size(); ++i) {
      EXPECT_EQ(children[static_cast<int>(i)], depth[i] == 3 ? 0 : 2)
          << show(m) << " loop " << i;
    }
  }
}

// The inner loop's header comes first in the code (lower block id) but is
// still nested inside the outer loop, which is entered by a forward goto.
// Ordering must follow depth, not header id.
TEST_F(DexVtTest, ordersLoopsByDepthNotHeaderId) {
  ClassCreator cc(DexType::make_type("LBackwards;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LBackwards;.m:(I)V"
      (
        (load-param v2)
        (const v0 0)
        (goto :outer)
        (:inner)
        (if-ge v1 v2 :inner_done)
        (add-int/lit v1 v1 1)
        (goto :inner)
        (:inner_done)
        (add-int/lit v0 v0 1)
        (:outer)
        (if-ge v0 v2 :done)
        (const v1 0)
        (goto :inner)
        (:done)
        (return-void)
      )
    )
  )"));
  auto* cls = cc.create();
  auto stores = make_stores(cls);
  auto conf = make_config();

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});

  const auto* rec = exporter.get_record(find_method(cls, "LBackwards;.m"));
  ASSERT_NE(rec, nullptr);
  ASSERT_EQ(rec->loops.size(), 2u) << rec->disasm;
  EXPECT_EQ(rec->loops[0].parent, -1);
  EXPECT_EQ(rec->loops[1].parent, 0);
  EXPECT_LT(rec->loops[1].header_blk, rec->loops[0].header_blk)
      << "fixture must put the inner header first\n"
      << rec->disasm;
}

namespace {

// Dex strings are MUTF-8: U+1F600 and U+1F601 are surrogate pairs there,
// four-byte sequences in UTF-8.
const std::string kMutfA = "\xed\xa0\xbd\xed\xb8\x80";
const std::string kMutfB = "\xed\xa0\xbd\xed\xb8\x81";
const std::string kUtfA = "\xf0\x9f\x98\x80";
const std::string kUtfB = "\xf0\x9f\x98\x81";

// Emits a class whose method kMutfA calls kMutfB inside a try block caught by
// type L<kMutfA>;, and returns the exported method records.
std::vector<Json::Value> emit_unicode_methods(bool facts) {
  ClassCreator cc(DexType::make_type("LUnicode;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(
      "(method (public static) \"LUnicode;." + kMutfA +
      ":()V\" ("
      "(.try_start a) (invoke-static () \"LUnicode;." +
      kMutfB +
      ":()V\")"
      "(.try_end a) (return-void) (.catch (a) \"L" +
      kMutfA +
      ";\")"
      "(move-exception v0) (throw v0)))"));
  cc.add_method(
      assembler::method_from_string("(method (public static) \"LUnicode;." +
                                    kMutfB + ":()V\" ((return-void)))"));
  auto* cls = cc.create();
  auto stores = make_stores(cls);
  Json::Value config;
  config["emit_dexvt_facts"] = facts;
  ConfigFiles conf(config);
  auto tmp = redex::make_tmp_dir("dexvt_unicode%%%%%%%%");
  conf.set_outdir(tmp.path);
  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  enhanced_dex_stats_t sizes;
  exporter.emit(conf, sizes);
  std::ifstream input(conf.metafile("redex-dexvt.ndjson"));
  std::string line;
  std::vector<Json::Value> methods;
  while (std::getline(input, line)) {
    Json::Value r;
    EXPECT_TRUE(Json::Reader().parse(line, r));
    if (r["kind"].asString() == "method") {
      methods.push_back(r);
    }
  }
  return methods;
}

} // namespace

TEST_F(DexVtTest, unicodeNamesAreUtf8InTheExport) {
  std::set<std::string> names;
  bool call_found = false;
  for (const auto& r : emit_unicode_methods(/* facts */ false)) {
    names.insert(r["obfuscated_name"].asString());
    call_found |= r["disasm"].asString().find("LUnicode;." + kUtfB + ":()V") !=
                  std::string::npos;
    EXPECT_FALSE(r.isMember("facts"));
  }
  EXPECT_EQ(names, (std::set<std::string>{"LUnicode;." + kUtfA + ":()V",
                                          "LUnicode;." + kUtfB + ":()V"}));
  EXPECT_TRUE(call_found);
}

namespace {
// A base class with a static field, a subclass that inherits it, and a method
// that references members, types and strings in several blocks, on both sides
// of a branch and in a protected call: what xrefs record.
std::vector<DexClass*> create_xref_classes() {
  ClassCreator base(DexType::make_type("LXBase;"));
  base.set_super(type::java_lang_Object());
  base.add_field(DexField::make_field("LXBase;.flag:Z")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  auto* base_cls = base.create();
  ClassCreator sub(DexType::make_type("LXSub;"));
  sub.set_super(DexType::make_type("LXBase;"));
  auto* sub_cls = sub.create();

  ClassCreator cc(DexType::make_type("LXrefs;"));
  cc.set_super(type::java_lang_Object());
  cc.add_field(DexField::make_field("LXrefs;.count:I")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LXrefs;.m:(Z)Ljava/lang/Class;"
      (
        (load-param v3)
        (const v0 1)
        (sput-boolean v0 "LXSub;.flag:Z")
        (sput v0 "LXrefs;.count:I")
        (sput v0 "LXrefs;.count:I")
        (const-class "LXSub;")
        (move-result-pseudo-object v1)
        (const-class "LXBase;")
        (move-result-pseudo-object v1)
        (invoke-static () "Ljava/lang/System;.currentTimeMillis:()J")
        (move-result-wide v1)
        (if-eqz v3 :other)
        (.try_start t)
        (invoke-static () "LXrefs;.n:()V")
        (.try_end t)
        (new-array v0 "[LXSub;")
        (move-result-pseudo-object v2)
        (const-string "hi")
        (move-result-pseudo-object v2)
        (const-class "LXrefs;")
        (move-result-pseudo-object v2)
        (return-object v2)
        (:other)
        (sput v0 "LXrefs;.count:I")
        (const v2 0)
        (return-object v2)
        (:handler)
        (.catch (t) "Ljava/io/IOException;")
        (move-exception v2)
        (return-object v2)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LXrefs;.n:()V"
      (
        (return-void)
      )
    )
  )"));
  return {base_cls, sub_cls, cc.create()};
}
} // namespace

namespace {
// An xref's target, formatted for test assertions: "#<id>" for a member id,
// else the decoded header text at position -(1 + ref) of `xref_names`.
std::string written_target(const Json::Value& manifest,
                           const Json::Value& ref) {
  const auto value = ref.asInt64();
  if (value >= 0) {
    return "#" + std::to_string(value);
  }
  const auto& names = manifest["xref_names"];
  const Json::Int64 at = -1 - value;
  EXPECT_LT(at, static_cast<Json::Int64>(names.size()));
  if (at >= static_cast<Json::Int64>(names.size())) {
    return "<out of range>";
  }
  return names[static_cast<Json::ArrayIndex>(at)].asString();
}
} // namespace

// The inherited write names `LXBase;.flag`; the repeated writes to
// `LXrefs;.count` in one block share an entry. The unread class literals,
// `new-array` and string literal are marked unused. The `currentTimeMillis`
// call is recorded by name and is not marked. The throw edge records the type
// it catches.
TEST_F(DexVtTest, emitsXrefs) {
  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes(create_xref_classes());
  stores.emplace_back(std::move(store));
  auto conf = make_config();
  auto tmp = redex::make_tmp_dir("dexvt_xrefs%%%%%%%%");
  conf.set_outdir(tmp.path);

  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals);
  auto [manifest, methods] = read_emitted(tmp.path);

  EXPECT_EQ(manifest["features"]["xrefs"].asInt(), 2);
  std::vector<std::string> kinds;
  for (const auto& k : manifest["xref_kinds"]) {
    kinds.push_back(k.asString());
  }
  ASSERT_EQ(kinds.size(), dexvt::kXrefKindNames.size());

  // Field ids, as the export numbers them.
  std::ifstream nd(conf.metafile("redex-dexvt.ndjson"));
  std::string line;
  std::map<std::string, uint32_t> field_ids;
  while (std::getline(nd, line)) {
    Json::Value r;
    Json::Reader().parse(line, r);
    if (r["kind"].asString() == "field") {
      field_ids[r["obfuscated_name"].asString()] = r["id"].asUInt();
    }
  }
  ASSERT_EQ(field_ids.count("LXBase;.flag:Z"), 1u);

  const auto& x = methods.at("LXrefs;.m:(Z)Ljava/lang/Class;")["xrefs"];
  std::set<Json::ArrayIndex> unused;
  for (const auto& i : x["unused"]) {
    unused.insert(i.asUInt());
  }
  const auto n = std::to_string(methods.at("LXrefs;.n:()V")["id"].asUInt());
  std::vector<std::string> rows;
  rows.reserve(x["blk"].size());
  for (Json::ArrayIndex i = 0; i < x["blk"].size(); ++i) {
    rows.push_back(kinds.at(x["kind"][i].asUInt()) + " " +
                   written_target(manifest, x["ref"][i]) +
                   (unused.count(i) != 0 ? " unused" : ""));
  }
  const auto flag = "#" + std::to_string(field_ids.at("LXBase;.flag:Z"));
  const auto count = "#" + std::to_string(field_ids.at("LXrefs;.count:I"));
  EXPECT_EQ(rows, (std::vector<std::string>{
                      "sput " + flag,
                      "sput " + count,
                      "const-class LXSub; unused",
                      "const-class LXBase; unused",
                      "invoke-static Ljava/lang/System;.currentTimeMillis:()J",
                      "invoke-static #" + n,
                      "catch Ljava/io/IOException;",
                      "new-array [LXSub; unused",
                      "const-string hi unused",
                      "const-class LXrefs;",
                      "sput " + count,
                  }));
  // The rows of one block precede those of a block with a larger id.
  for (Json::ArrayIndex i = 1; i < x["blk"].size(); ++i) {
    EXPECT_LE(x["blk"][i - 1].asUInt(), x["blk"][i].asUInt());
  }
}

namespace {
// The xrefs of each method of `classes`, one "kind ref[ unused]" string per
// entry.
std::map<std::string, std::vector<std::string>> emitted_xrefs(
    const std::vector<DexClass*>& classes) {
  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes(classes);
  stores.emplace_back(std::move(store));
  auto conf = make_config();
  auto tmp = redex::make_tmp_dir("dexvt_xrefs%%%%%%%%");
  conf.set_outdir(tmp.path);
  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals);
  auto [manifest, methods] = read_emitted(tmp.path);
  std::map<std::string, std::vector<std::string>> out;
  for (const auto& [name, r] : methods) {
    const auto& x = r["xrefs"];
    std::set<Json::ArrayIndex> unused;
    for (const auto& i : x["unused"]) {
      unused.insert(i.asUInt());
    }
    for (Json::ArrayIndex i = 0; i < x["blk"].size(); ++i) {
      const auto target = written_target(manifest, x["ref"][i]);
      out[name].push_back(
          manifest["xref_kinds"][x["kind"][i].asUInt()].asString() + " " +
          (target[0] == '#' ? "#" : target) +
          (unused.count(i) != 0 ? " unused" : ""));
    }
  }
  return out;
}
} // namespace

// In a try region an instruction that can throw ends its block and its
// move-result-pseudo starts the next one; its value is still found unused.
TEST_F(DexVtTest, marksUnusedValuesInsideTryRegions) {
  ClassCreator cc(DexType::make_type("LTry;"));
  cc.set_super(type::java_lang_Object());
  cc.add_field(DexField::make_field("LTry;.f:Ljava/lang/Object;")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LTry;.m:()V"
      (
        (.try_start t)
        (const-class "LTry;")
        (move-result-pseudo-object v0)
        (sget-object "LTry;.f:Ljava/lang/Object;")
        (move-result-pseudo-object v0)
        (.try_end t)
        (return-void)
        (:h)
        (.catch (t) "Ljava/lang/Exception;")
        (return-void)
      )
    )
  )"));
  const auto rows = emitted_xrefs({cc.create()}).at("LTry;.m:()V");
  EXPECT_EQ(rows, (std::vector<std::string>{
                      "const-class LTry; unused",
                      "catch Ljava/lang/Exception;",
                      "sget # unused",
                      "catch Ljava/lang/Exception;",
                  }));
}

// A member without an export id is written by its deobfuscated name: the
// abstract method a call resolves to by the method's own name, and a native
// method without one by its class's.
TEST_F(DexVtTest, writesNamedMembersDeobfuscated) {
  ClassCreator lc(DexType::make_type("LX/0Ab;"));
  lc.set_super(type::java_lang_Object());
  lc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* abstract_method = DexMethod::make_method("LX/0Ab;.a:()V")
                              ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                              /* is_virtual */ true);
  abstract_method->set_deobfuscated_name("Lcom/foo/Listener;.onEvent:()V");
  lc.add_method(abstract_method);
  auto* listener = lc.create();
  listener->set_deobfuscated_name("Lcom/foo/Listener;");

  ClassCreator nc(DexType::make_type("LX/0Nc;"));
  nc.set_super(type::java_lang_Object());
  nc.add_method(DexMethod::make_method("LX/0Nc;.b:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_NATIVE,
                                    /* is_virtual */ false));
  auto* native = nc.create();
  native->set_deobfuscated_name("Lcom/foo/Native;");

  ClassCreator cc(DexType::make_type("LCall;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LCall;.m:(LX/0Ab;)V"
      (
        (load-param-object v0)
        (invoke-interface (v0) "LX/0Ab;.a:()V")
        (invoke-static () "LX/0Nc;.b:()V")
        (return-void)
      )
    )
  )"));
  EXPECT_EQ(
      emitted_xrefs({listener, native, cc.create()}).at("LCall;.m:(LX/0Ab;)V"),
      (std::vector<std::string>{
          "invoke-interface Lcom/foo/Listener;.onEvent:()V",
          "invoke-static Lcom/foo/Native;.b:()V",
      }));
}

// Strings are written decoded: a newline is distinct from the six characters
// of its escape, and an embedded NUL does not truncate its reference target.
TEST_F(DexVtTest, writesStringsDecoded) {
  ClassCreator cc(DexType::make_type("LStr;"));
  cc.set_super(type::java_lang_Object());
  auto* m = assembler::method_from_string(R"(
    (method (public static) "LStr;.m:()V"
      (
        (const-string "x")
        (move-result-pseudo-object v0)
        (const-string "y")
        (move-result-pseudo-object v0)
        (const-string "z")
        (move-result-pseudo-object v0)
        (return-void)
      )
    )
  )");
  const std::vector<const DexString*> strings = {
      DexString::make_string("\n"), DexString::make_string("\\u000a"),
      DexString::make_string("a\xc0\x80"
                             "b")};
  size_t i = 0;
  for (auto& mie : InstructionIterable(m->get_code())) {
    if (mie.insn->opcode() == OPCODE_CONST_STRING) {
      mie.insn->set_string(strings.at(i++));
    }
  }
  cc.add_method(m);
  EXPECT_EQ(emitted_xrefs({cc.create()}).at("LStr;.m:()V"),
            (std::vector<std::string>{
                "const-string \n unused", "const-string \\u000a unused",
                "const-string " + std::string("a\0b", 3) + " unused"}));
}

// Two strings written alike (a lone surrogate and U+FFFD are both written as
// U+FFFD) share one entry, whose value is read when either is.
TEST_F(DexVtTest, mergesStringsWrittenAlike) {
  ClassCreator cc(DexType::make_type("LSur2;"));
  cc.set_super(type::java_lang_Object());
  auto* m = assembler::method_from_string(R"(
    (method (public static) "LSur2;.m:()Ljava/lang/String;"
      (
        (const-string "x")
        (move-result-pseudo-object v0)
        (const-string "y")
        (move-result-pseudo-object v1)
        (return-object v1)
      )
    )
  )");
  const std::vector<const DexString*> strings = {
      DexString::make_string("a\xED\xA0\x80"
                             "b"),
      DexString::make_string("a\xEF\xBF\xBD"
                             "b")};
  size_t i = 0;
  for (auto& mie : InstructionIterable(m->get_code())) {
    if (mie.insn->opcode() == OPCODE_CONST_STRING) {
      mie.insn->set_string(strings.at(i++));
    }
  }
  cc.add_method(m);
  EXPECT_EQ(emitted_xrefs({cc.create()}).at("LSur2;.m:()Ljava/lang/String;"),
            (std::vector<std::string>{"const-string a\xEF\xBF\xBD"
                                      "b"}));
}

// A string reference target is written as UTF-8: a supplementary character
// (U+1F9D9, a surrogate pair in MUTF-8) as one code point, and a lone
// surrogate, which UTF-8 cannot encode and a Java string may hold, as U+FFFD.
TEST_F(DexVtTest, writesSurrogatesOfStringsAsUtf8) {
  ClassCreator cc(DexType::make_type("LSur;"));
  cc.set_super(type::java_lang_Object());
  auto* m = assembler::method_from_string(R"(
    (method (public static) "LSur;.m:()V"
      (
        (const-string "x")
        (move-result-pseudo-object v0)
        (const-string "y")
        (move-result-pseudo-object v0)
        (return-void)
      )
    )
  )");
  const std::vector<const DexString*> strings = {
      DexString::make_string("\xED\xA0\xBE\xED\xB7\x99"),
      DexString::make_string("a\xED\xA0\x80"
                             "b")};
  size_t i = 0;
  for (auto& mie : InstructionIterable(m->get_code())) {
    if (mie.insn->opcode() == OPCODE_CONST_STRING) {
      mie.insn->set_string(strings.at(i++));
    }
  }
  cc.add_method(m);
  EXPECT_EQ(emitted_xrefs({cc.create()}).at("LSur;.m:()V"),
            (std::vector<std::string>{"const-string \xF0\x9F\xA7\x99 unused",
                                      "const-string a\xEF\xBF\xBD"
                                      "b unused"}));
}

// Every name a reference targets is written once, in the manifest's
// `xref_names`; each named entry names it by position, and every name is used.
TEST_F(DexVtTest, writesEachXrefNameOnce) {
  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes(create_xref_classes());
  stores.emplace_back(std::move(store));
  auto conf = make_config();
  auto tmp = redex::make_tmp_dir("dexvt_xrefs%%%%%%%%");
  conf.set_outdir(tmp.path);
  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals);
  auto [manifest, methods] = read_emitted(tmp.path);
  const auto& names = manifest["xref_names"];
  ASSERT_TRUE(names.isArray());
  std::set<std::string> distinct;
  for (const auto& name : names) {
    distinct.insert(name.asString());
  }
  EXPECT_EQ(distinct.size(), names.size());
  std::set<Json::ArrayIndex> used;
  for (const auto& [name, r] : methods) {
    for (const auto& ref : r["xrefs"]["ref"]) {
      ASSERT_TRUE(ref.isIntegral());
      if (ref.asInt64() < 0) {
        const Json::Int64 at = -1 - ref.asInt64();
        ASSERT_LT(at, static_cast<Json::Int64>(names.size()));
        used.insert(static_cast<Json::ArrayIndex>(at));
      }
    }
  }
  EXPECT_EQ(used.size(), names.size());
  EXPECT_EQ(distinct.count("Ljava/io/IOException;"), 1u);
  EXPECT_EQ(distinct.count("hi"), 1u);
}

// Method records are written in id order, each at the byte offset the sidecar
// gives it, and those offsets increase. (40 methods fit in one emit batch.)
TEST_F(DexVtTest, writesMethodRecordsInIdOrderAtTheirSidecarOffsets) {
  ClassCreator cc(DexType::make_type("LMany;"));
  cc.set_super(type::java_lang_Object());
  for (int i = 0; i < 40; ++i) {
    cc.add_method(assembler::method_from_string(
        "(method (public static) \"LMany;.m" + std::to_string(i) +
        ":()V\" ((const-string \"s" + std::to_string(i % 7) +
        "\") (move-result-pseudo-object v0) (return-void)))"));
  }
  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes({cc.create()});
  stores.emplace_back(std::move(store));
  auto conf = make_config();
  auto tmp = redex::make_tmp_dir("dexvt_order%%%%%%%%");
  conf.set_outdir(tmp.path);
  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals);
  std::ifstream nd(conf.metafile("redex-dexvt.ndjson"));
  std::string all((std::istreambuf_iterator<char>(nd)),
                  std::istreambuf_iterator<char>());
  std::ifstream side(conf.metafile("redex-dexvt.sidecar.tsv"));
  std::string row;
  int64_t last_id = -1;
  uint64_t last_off = 0;
  size_t seen = 0;
  while (std::getline(side, row)) {
    std::istringstream cols(row);
    int64_t id = 0;
    uint64_t off = 0;
    cols >> id >> off;
    const auto end = all.find('\n', off);
    ASSERT_NE(end, std::string::npos);
    Json::Value r;
    ASSERT_TRUE(Json::Reader().parse(all.substr(off, end - off), r));
    EXPECT_EQ(r["id"].asInt64(), id);
    if (r["kind"].asString() == "method") {
      EXPECT_GT(id, last_id);
      if (last_id >= 0) {
        EXPECT_GT(off, last_off);
      }
      last_id = id;
      last_off = off;
      ++seen;
    }
  }
  EXPECT_EQ(seen, 40u);
}

namespace {
// Emits LFoo; and LCallers; with the given config, and returns the manifest
// and every class record by name.
std::pair<Json::Value, std::map<std::string, Json::Value>> emit_class_records(
    const Json::Value& config, const std::vector<DexClass*>& more = {}) {
  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes({create_foo_class(), create_caller_class()});
  store.add_classes(more);
  stores.emplace_back(std::move(store));
  ConfigFiles conf(config);
  auto tmp = redex::make_tmp_dir("dexvt_class_records%%%%%%%%");
  conf.set_outdir(tmp.path);
  dexvt::Exporter exporter;
  exporter.capture_pre_lowering(stores, conf,
                                baseline_profiles::Dex2oatModel{});
  enhanced_dex_stats_t totals;
  exporter.emit(conf, totals);
  std::ifstream nd(conf.metafile("redex-dexvt.ndjson"));
  std::string line;
  Json::Value manifest;
  std::map<std::string, Json::Value> classes;
  if (std::getline(nd, line)) {
    Json::Reader().parse(line, manifest);
  }
  while (std::getline(nd, line)) {
    Json::Value r;
    Json::Reader().parse(line, r);
    if (r["kind"].asString() == "class") {
      classes[r["class"].asString()] = r;
    }
  }
  return {manifest, classes};
}
} // namespace

// A listed input class carries its row, without its trailing zeros; an
// unlisted input class carries none. The manifest names the interactions.
TEST_F(DexVtTest, emitsClassFrequencies) {
  auto tmp = redex::make_tmp_dir("dexvt_class_freqs%%%%%%%%");
  const auto path = (std::filesystem::path(tmp.path) / "freqs.txt").string();
  {
    std::ofstream out(path);
    out << "ColdStart BackgroundSet 123 456\n";
    out << "LFoo;,100 0 3 0\n";
    out << "LGone;,7 7 7\n";
  }
  Json::Value config;
  config["class_frequencies"] = path;
  auto [manifest, classes] = emit_class_records(config);

  EXPECT_EQ(manifest["features"]["class_frequencies"].asInt(), 2);
  ASSERT_EQ(manifest["class_frequency_interactions"].size(), 4u);
  EXPECT_EQ(manifest["class_frequency_interactions"][0].asString(),
            "ColdStart");
  const auto& foo = classes.at("LFoo;")["frequencies"];
  ASSERT_EQ(foo.size(), 3u);
  EXPECT_EQ(foo[0].asUInt(), 100u);
  EXPECT_EQ(foo[1].asUInt(), 0u);
  EXPECT_EQ(foo[2].asUInt(), 3u);
  EXPECT_FALSE(classes.at("LCallers;").isMember("frequencies"));
}

// A listed input class whose values are all zero carries an empty row, which
// tells it apart from a class the file does not list.
TEST_F(DexVtTest, emitsAnEmptyRowForAListedClassWithOnlyZeros) {
  auto tmp = redex::make_tmp_dir("dexvt_class_freqs_zero%%%%%%%%");
  const auto path = (std::filesystem::path(tmp.path) / "freqs.txt").string();
  {
    std::ofstream out(path);
    out << "ColdStart BackgroundSet\n";
    out << "LFoo;,0 0\n";
  }
  Json::Value config;
  config["class_frequencies"] = path;
  auto [manifest, classes] = emit_class_records(config);

  const auto& foo = classes.at("LFoo;");
  ASSERT_TRUE(foo.isMember("frequencies"));
  EXPECT_TRUE(foo["frequencies"].isArray());
  EXPECT_EQ(foo["frequencies"].size(), 0u);
  EXPECT_FALSE(classes.at("LCallers;").isMember("frequencies"));
}

// A class Redex creates can carry a name another class had in the build the
// class frequencies file was recorded on. This test uses `ClassCreator`'s
// default DEX location, which has an empty file name; the class is marked as
// created by Redex and gets no `frequencies`, even when the file lists its
// name.
TEST_F(DexVtTest, aClassRedexCreatedGetsNoClassFrequencies) {
  auto tmp = redex::make_tmp_dir("dexvt_class_freqs_made%%%%%%%%");
  const auto path = (std::filesystem::path(tmp.path) / "freqs.txt").string();
  {
    std::ofstream out(path);
    out << "ColdStart\n";
    out << "LFoo;,90\n";
    out << "LOutlined$0$13$0;,84\n";
  }
  ClassCreator made(DexType::make_type("LOutlined$0$13$0;"));
  made.set_super(type::java_lang_Object());
  Json::Value config;
  config["class_frequencies"] = path;
  auto [manifest, classes] = emit_class_records(config, {made.create()});

  const auto& outlined = classes.at("LOutlined$0$13$0;");
  EXPECT_FALSE(outlined.isMember("frequencies"));
  EXPECT_TRUE(outlined["created_by_redex"].asBool());
  EXPECT_EQ(classes.at("LFoo;")["frequencies"][0].asUInt(), 90u);
  EXPECT_FALSE(classes.at("LFoo;").isMember("created_by_redex"));
}

// A build without class frequencies records none, and says so by leaving the
// feature out.
TEST_F(DexVtTest, noClassFrequenciesWithoutTheFile) {
  ClassCreator made(DexType::make_type("LOutlined$1;"));
  made.set_super(type::java_lang_Object());
  auto [manifest, classes] = emit_class_records(Json::Value(), {made.create()});
  EXPECT_FALSE(manifest["features"].isMember("class_frequencies"));
  EXPECT_FALSE(manifest.isMember("class_frequency_interactions"));
  EXPECT_FALSE(classes.at("LFoo;").isMember("frequencies"));
  // Without the feature, nothing says which classes Redex created.
  EXPECT_FALSE(classes.at("LOutlined$1;").isMember("created_by_redex"));
}
