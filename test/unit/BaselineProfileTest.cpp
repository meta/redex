/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <sstream>

#include "BaselineProfile.h"
#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "DexAnnotation.h"
#include "GlobalConfig.h"
#include "IRAssembler.h"
#include "RedexTest.h"
#include "Show.h"
#include "TypeUtil.h"

namespace bp = baseline_profiles;

namespace {

// A body of exactly `code_units` 2-byte code units: `nop` and `return-void`
// are one each.
std::string body_with_code_units(uint32_t code_units) {
  always_assert(code_units >= 1);
  std::ostringstream ss;
  ss << "(";
  for (uint32_t i = 1; i < code_units; ++i) {
    ss << "(nop)";
  }
  ss << "(return-void))";
  return ss.str();
}

} // namespace

class BaselineProfileTest : public RedexTest {
 public:
  // Creates `LC<n>;` holding a single method, so each method under test gets
  // its own class and the scope stays easy to read.
  DexMethod* create_method(const std::string& name,
                           DexAccessFlags access,
                           uint32_t code_units,
                           bool never_compile = false) {
    auto type_name = "LC" + std::to_string(m_classes.size()) + ";";
    ClassCreator creator(DexType::make_type(type_name));
    creator.set_super(type::java_lang_Object());

    auto* method = dynamic_cast<DexMethod*>(
        DexMethod::make_method(type_name + "." + name + ":()V"));
    always_assert(method != nullptr);
    if (never_compile) {
      // attach_annotation_set rejects a method that is already concrete.
      method->set_access(access);
      auto anno_set = std::make_unique<DexAnnotationSet>();
      anno_set->add_annotation(std::make_unique<DexAnnotation>(
          type::dalvik_annotation_optimization_NeverCompile(),
          DexAnnotationVisibility::DAV_BUILD));
      always_assert(method->attach_annotation_set(std::move(anno_set)));
    }
    // The access flags have to be read from the argument: the method is not a
    // def yet, so is_static() and friends would assert.
    bool is_virtual =
        (access & (ACC_STATIC | ACC_CONSTRUCTOR | ACC_PRIVATE)) == 0;
    method->make_concrete(access, is_virtual);
    if (code_units > 0) {
      method->set_code(
          assembler::ircode_from_string(body_with_code_units(code_units)));
      method->get_code()->build_cfg();
    }
    method->set_deobfuscated_name(show(method));

    creator.add_method(method);
    m_classes.push_back(creator.create());
    return method;
  }

  // A static method with body `code` and prototype `proto`, in its own class.
  DexMethod* create_method_with_body(const std::string& name,
                                     const std::string& code,
                                     const std::string& proto = "()V") {
    auto type_name = "LC" + std::to_string(m_classes.size()) + ";";
    ClassCreator creator(DexType::make_type(type_name));
    creator.set_super(type::java_lang_Object());
    auto* method = DexMethod::make_method(type_name + "." + name + ":" + proto)
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                       /* is_virtual */ false);
    method->set_code(assembler::ircode_from_string(code));
    method->get_code()->build_cfg();
    method->set_deobfuscated_name(show(method));
    creator.add_method(method);
    m_classes.push_back(creator.create());
    return method;
  }

  // A one-code-unit method that hands back a reference instead of returning
  // void, which is the shape the return-kind ranking key has to separate.
  DexMethod* create_object_returning_method(const std::string& name) {
    auto type_name = "LC" + std::to_string(m_classes.size()) + ";";
    ClassCreator creator(DexType::make_type(type_name));
    creator.set_super(type::java_lang_Object());

    auto* method =
        DexMethod::make_method(type_name + "." + name + ":()Ljava/lang/Object;")
            ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
    method->set_code(assembler::ircode_from_string("((return-object v0))"));
    method->get_code()->build_cfg();
    method->set_deobfuscated_name(show(method));

    creator.add_method(method);
    m_classes.push_back(creator.create());
    return method;
  }

  // Puts every method in one class, so deobfuscated-name ordering is the
  // method-name ordering and is decoupled from creation order. `sizes` is
  // parallel to `names`.
  void create_methods_in_one_class(const std::vector<std::string>& names,
                                   const std::vector<uint32_t>& sizes) {
    always_assert(names.size() == sizes.size());
    ClassCreator creator(DexType::make_type("LMulti;"));
    creator.set_super(type::java_lang_Object());
    for (size_t i = 0; i < names.size(); ++i) {
      auto* method = DexMethod::make_method("LMulti;." + names[i] + ":()V")
                         ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
      method->set_code(
          assembler::ircode_from_string(body_with_code_units(sizes[i])));
      method->get_code()->build_cfg();
      method->set_deobfuscated_name(show(method));
      creator.add_method(method);
    }
    m_classes.push_back(creator.create());
  }

  const Scope& scope() const { return m_classes; }

 private:
  Scope m_classes;
};

// ---------------------------------------------------------------------------
// uncompilable_reason: one test per gate dex2oat applies.
// ---------------------------------------------------------------------------

TEST_F(BaselineProfileTest, plain_method_is_compilable) {
  auto* m = create_method("plain", ACC_PUBLIC, /* code_units */ 4);
  EXPECT_EQ(bp::uncompilable_reason(m, bp::Dex2oatModel{}),
            bp::UncompilableReason::kNone);
}

TEST_F(BaselineProfileTest, abstract_method_has_no_code) {
  auto* m = create_method("abs", ACC_PUBLIC | ACC_ABSTRACT, /* none */ 0);
  EXPECT_EQ(bp::uncompilable_reason(m, bp::Dex2oatModel{}),
            bp::UncompilableReason::kNoCode);
}

TEST_F(BaselineProfileTest, native_method_has_no_code) {
  auto* m = create_method("nat", ACC_PUBLIC | ACC_NATIVE, /* none */ 0);
  EXPECT_EQ(bp::uncompilable_reason(m, bp::Dex2oatModel{}),
            bp::UncompilableReason::kNoCode);
}

TEST_F(BaselineProfileTest, static_constructor_is_clinit) {
  auto* m = create_method("<clinit>", ACC_STATIC | ACC_CONSTRUCTOR, 4);
  EXPECT_EQ(bp::uncompilable_reason(m, bp::Dex2oatModel{}),
            bp::UncompilableReason::kClinit);
}

// dex2oat's gate is ACC_CONSTRUCTOR *and* ACC_STATIC. An instance constructor
// carries ACC_CONSTRUCTOR alone and is compiled normally. Instance
// constructors are a large fraction of a real profile, so a gate that keyed on
// ACC_CONSTRUCTOR would silently throw them away.
TEST_F(BaselineProfileTest, instance_constructor_is_compilable) {
  auto* m = create_method("<init>", ACC_PUBLIC | ACC_CONSTRUCTOR, 4);
  EXPECT_EQ(bp::uncompilable_reason(m, bp::Dex2oatModel{}),
            bp::UncompilableReason::kNone);
}

TEST_F(BaselineProfileTest, never_compile_annotation_is_honored) {
  auto* m = create_method("nc", ACC_PUBLIC, 4, /* never_compile */ true);
  EXPECT_EQ(bp::uncompilable_reason(m, bp::Dex2oatModel{}),
            bp::UncompilableReason::kNeverCompile);
}

namespace {

// `first`, then `count` copies of `insns`, then `return-void`.
std::string repeated_body(const std::string& insns,
                          int count,
                          const std::string& first = "") {
  std::string body = "(" + first;
  for (int i = 0; i < count; ++i) {
    body += insns;
  }
  return body + "(return-void))";
}

} // namespace

// After register allocation, the gate sizes code as the backend emits it. A
// `move-object` into v20 is a 2-unit `move-object/from16`, so a `const/4` (1
// unit), 5,001 such moves and a `return-void` are 10,004 code units, over the
// limit, although `IRInstruction::size` counts each `move-object` as one unit.
// Before register allocation, when the registers are not final, the gate
// keeps that estimate.
TEST_F(BaselineProfileTest, huge_method_gate_sizes_allocated_registers) {
  auto* m = create_method_with_body(
      "wide_moves",
      repeated_body("(move-object v20 v3)", 5001, /* first */ "(const v3 0)"));
  const bp::Dex2oatModel allocated{.registers_allocated = true};

  EXPECT_EQ(bp::dex2oat_code_units(m, allocated), 10004u);
  EXPECT_EQ(bp::uncompilable_reason(m, allocated),
            bp::UncompilableReason::kHugeMethod);
  EXPECT_EQ(bp::dex2oat_code_units(m, bp::Dex2oatModel{}), 5005u);
  EXPECT_EQ(bp::uncompilable_reason(m, bp::Dex2oatModel{}),
            bp::UncompilableReason::kNone);
}

// The other direction: `IRInstruction::size` counts each `const` as the 3-unit
// `const`, but a small value into a low register is a 1-unit `const/4`. So
// 3,334 of them and a `return-void` are 3,335 code units, which pass the
// huge-method gate, while the estimate of 10,003 is over the limit.
TEST_F(BaselineProfileTest, huge_method_gate_admits_small_constants) {
  auto* m = create_method_with_body("small_constants",
                                    repeated_body("(const v0 0)", 3334));
  const bp::Dex2oatModel allocated{.registers_allocated = true};

  EXPECT_EQ(bp::dex2oat_code_units(m, allocated), 3335u);
  EXPECT_EQ(bp::uncompilable_reason(m, allocated),
            bp::UncompilableReason::kNone);
  EXPECT_EQ(bp::dex2oat_code_units(m, bp::Dex2oatModel{}), 10003u);
  EXPECT_EQ(bp::uncompilable_reason(m, bp::Dex2oatModel{}),
            bp::UncompilableReason::kHugeMethod);
}

// After register allocation the gate also counts what laying out the dex adds.
// The fill-array-data payload of this method follows 5 code units of
// instructions, so a `nop` aligns it: 24 code units, over a limit of 23. The
// estimate, 23, has every instruction right but leaves out the alignment.
TEST_F(BaselineProfileTest, huge_method_gate_counts_payload_alignment) {
  auto* m = create_method_with_body(
      "aligned_payload",
      "((load-param-object v0) (nop) "
      "(fill-array-data v0 #4 (0 1 2 3 4 5 6)) (return-void))",
      "([I)V");
  const bp::Dex2oatModel allocated{.huge_method_max = 23,
                                   .registers_allocated = true};

  EXPECT_EQ(bp::dex2oat_code_units(m, allocated), 24u);
  EXPECT_EQ(bp::uncompilable_reason(m, allocated),
            bp::UncompilableReason::kHugeMethod);
  const bp::Dex2oatModel estimated{.huge_method_max = 23};
  EXPECT_EQ(bp::dex2oat_code_units(m, estimated), 23u);
  EXPECT_EQ(bp::uncompilable_reason(m, estimated),
            bp::UncompilableReason::kNone);
}

// A `const-string` counts as the 2-unit `const-string` lowering emits. The dex
// holds the 3-unit `const-string/jumbo` only for a string whose index there
// does not fit 16 bits, which is decided when the dex is written, so the gate
// admits such a method rather than drop one dex2oat compiles: 3,334 loads of
// one string and a `return-void` are 6,669 code units, while as
// `const-string/jumbo` they would be 10,003, over the default limit.
TEST_F(BaselineProfileTest, huge_method_gate_counts_const_string_as_emitted) {
  auto* m = create_method_with_body(
      "many_strings",
      repeated_body("(const-string \"s\") (move-result-pseudo-object v0)",
                    3334));
  const bp::Dex2oatModel allocated{.registers_allocated = true};

  EXPECT_EQ(bp::dex2oat_code_units(m, allocated), 6669u);
  EXPECT_EQ(bp::uncompilable_reason(m, allocated),
            bp::UncompilableReason::kNone);
}

// ART's IsHugeMethod is a strict `>`, so a method sitting exactly on the
// threshold still compiles.
TEST_F(BaselineProfileTest, huge_method_gate_is_strictly_greater_than) {
  auto* at_limit = create_method("at_limit", ACC_PUBLIC, 10);
  auto* over_limit = create_method("over_limit", ACC_PUBLIC, 11);

  EXPECT_EQ(bp::uncompilable_reason(at_limit,
                                    bp::Dex2oatModel{.huge_method_max = 10}),
            bp::UncompilableReason::kNone);
  EXPECT_EQ(bp::uncompilable_reason(over_limit,
                                    bp::Dex2oatModel{.huge_method_max = 10}),
            bp::UncompilableReason::kHugeMethod);
  // The same method passes once the gate is raised above it.
  EXPECT_EQ(bp::uncompilable_reason(over_limit,
                                    bp::Dex2oatModel{.huge_method_max = 11}),
            bp::UncompilableReason::kNone);
  // `compute_dex2oat_facts` gives the same answers, with the size it compared.
  auto at_limit_facts = bp::compute_dex2oat_facts(
      at_limit, bp::Dex2oatModel{.huge_method_max = 10});
  EXPECT_EQ(at_limit_facts.reason, bp::UncompilableReason::kNone);
  EXPECT_EQ(at_limit_facts.code_units,
            bp::dex2oat_code_units(at_limit, bp::Dex2oatModel{}));
  auto over_limit_facts = bp::compute_dex2oat_facts(
      over_limit, bp::Dex2oatModel{.huge_method_max = 10});
  EXPECT_EQ(over_limit_facts.reason, bp::UncompilableReason::kHugeMethod);
  EXPECT_EQ(over_limit_facts.code_units,
            bp::dex2oat_code_units(over_limit, bp::Dex2oatModel{}));
}

// Pins the constant the gate defaults to. ART's kDefaultHugeMethodThreshold is
// 10000; Redex's unrelated assessments::HUGE_METHOD_THRESHOLD is 9000, and
// reaching for that one instead would strip methods dex2oat compiles fine.
TEST_F(BaselineProfileTest, global_huge_method_max) {
  ConfigFiles unparsed(Json::nullValue);
  EXPECT_EQ(bp::get_huge_method_max(unparsed), bp::DEFAULT_ART_HUGE_METHOD_MAX);

  ConfigFiles defaults(Json::nullValue);
  defaults.parse_global_config();
  EXPECT_EQ(bp::get_huge_method_max(defaults), bp::DEFAULT_ART_HUGE_METHOD_MAX);

  Json::Value json;
  json["dex2oat"]["huge_method_max"] = 123;
  ConfigFiles overridden(json);
  overridden.parse_global_config();
  EXPECT_EQ(bp::get_huge_method_max(overridden), 123);
}

TEST_F(BaselineProfileTest, dex2oat_model_from_config) {
  Json::Value json;
  json["dex2oat"]["huge_method_max"] = 123;
  ConfigFiles conf(json);
  conf.parse_global_config();

  auto before_regalloc = bp::get_dex2oat_model(conf, false);
  EXPECT_EQ(before_regalloc.huge_method_max, 123u);
  EXPECT_FALSE(before_regalloc.registers_allocated);

  auto after_regalloc = bp::get_dex2oat_model(conf, true);
  EXPECT_EQ(after_regalloc.huge_method_max, 123u);
  EXPECT_TRUE(after_regalloc.registers_allocated);
}

TEST_F(BaselineProfileTest, default_huge_method_max_matches_art) {
  EXPECT_EQ(bp::DEFAULT_ART_HUGE_METHOD_MAX, 10000u);

  auto* under = create_method("under", ACC_PUBLIC, 10000);
  auto* over = create_method("over", ACC_PUBLIC, 10001);
  EXPECT_EQ(bp::uncompilable_reason(under, bp::Dex2oatModel{}),
            bp::UncompilableReason::kNone);
  EXPECT_EQ(bp::uncompilable_reason(over, bp::Dex2oatModel{}),
            bp::UncompilableReason::kHugeMethod);
}

// ---------------------------------------------------------------------------
// flags_request_compilation
// ---------------------------------------------------------------------------

TEST_F(BaselineProfileTest, flags_request_compilation_matches_art_gate) {
  auto flags = [](bool hot, bool startup, bool post_startup) {
    bp::MethodFlags f;
    f.hot = hot;
    f.startup = startup;
    f.post_startup = post_startup;
    return f;
  };
  // IsHotMethod() || (!IsLowMemoryMode() && IsStartupMethod())
  EXPECT_TRUE(bp::flags_request_compilation(flags(true, false, false)));
  EXPECT_TRUE(bp::flags_request_compilation(flags(false, true, false)));
  EXPECT_TRUE(bp::flags_request_compilation(flags(true, true, true)));
  // Post-startup alone is never compiled anywhere.
  EXPECT_FALSE(bp::flags_request_compilation(flags(false, false, true)));
  EXPECT_FALSE(bp::flags_request_compilation(flags(false, false, false)));
}

// ---------------------------------------------------------------------------
// select_smallest_topoff_methods
// ---------------------------------------------------------------------------

namespace {

std::vector<std::string> names_of(const std::vector<DexMethod*>& methods) {
  std::vector<std::string> names;
  names.reserve(methods.size());
  for (auto* m : methods) {
    names.push_back(show_deobfuscated(m));
  }
  std::sort(names.begin(), names.end());
  return names;
}

} // namespace

// Size decides, and it outranks the name tie-break: the two selected here are
// the two that sort LAST by name.
TEST_F(BaselineProfileTest, topoff_picks_the_smallest_methods) {
  create_methods_in_one_class({"a", "b", "y", "z"}, {30, 20, 10, 1});

  bp::BaselineProfile profile;
  auto selection = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 2, bp::Dex2oatModel{});

  EXPECT_EQ(selection.candidates, 4u);
  EXPECT_EQ(names_of(selection.methods),
            (std::vector<std::string>{"LMulti;.y:()V", "LMulti;.z:()V"}));
}

// After register allocation, top-off ranks methods by the size the backend
// emits. `consts` is 7 code units by `IRInstruction::size` and 3 in the dex
// (two `const/4` and a `return-void`); `wide_move` is 5 and 4 (`const/4`,
// `move-object/from16` and `return-void`). So the smaller method in the dex
// wins only once registers are allocated.
TEST_F(BaselineProfileTest, topoff_ranks_by_emitted_size) {
  auto* consts = create_method_with_body(
      "consts", "((const v0 0) (const v1 0) (return-void))");
  auto* wide_move = create_method_with_body(
      "wide_move", "((const v3 0) (move-object v20 v3) (return-void))");

  bp::BaselineProfile profile;
  const bp::Dex2oatModel allocated{.registers_allocated = true};
  auto selection = bp::select_smallest_topoff_methods(scope(), profile,
                                                      /* count */ 1, allocated);
  EXPECT_EQ(names_of(selection.methods), names_of({consts}));

  auto estimated = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 1, bp::Dex2oatModel{});
  EXPECT_EQ(names_of(estimated.methods), names_of({wide_move}));
}

TEST_F(BaselineProfileTest, topoff_skips_methods_already_in_the_profile) {
  auto* tiny = create_method("tiny", ACC_PUBLIC, 1);
  auto* small = create_method("small", ACC_PUBLIC, 2);
  auto* medium = create_method("medium", ACC_PUBLIC, 3);

  bp::BaselineProfile profile;
  bp::MethodFlags hot;
  hot.hot = true;
  profile.methods.emplace(tiny, hot);

  auto selection = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 2, bp::Dex2oatModel{});

  EXPECT_EQ(selection.candidates, 2u);
  EXPECT_EQ(names_of(selection.methods), names_of({small, medium}));
}

// The candidate scope is how the caller says "these are the classes that ship
// alongside the profile". Anything outside it is dropped when the profile is
// converted to binary form, so it must never be selected -- not even when it is
// the smallest method available, which is exactly when the ranking wants it.
TEST_F(BaselineProfileTest, topoff_only_draws_from_the_candidate_scope) {
  auto* in_scope = create_method("in_scope", ACC_PUBLIC, 5);
  create_method("out_of_scope", ACC_PUBLIC, 1);

  Scope candidate_scope{type_class(in_scope->get_class())};
  bp::BaselineProfile profile;
  auto selection =
      bp::select_smallest_topoff_methods(candidate_scope, profile,
                                         /* count */ 10, bp::Dex2oatModel{});

  EXPECT_EQ(selection.candidates, 1u);
  EXPECT_EQ(names_of(selection.methods), names_of({in_scope}));
}

// Padding must clear the same gates the profile's own entries do. An
// uncompilable padding entry would occupy an entry without ever becoming
// compiled code, so the AOT output would not actually be held steady.
TEST_F(BaselineProfileTest, topoff_skips_uncompilable_candidates) {
  create_method("<clinit>", ACC_STATIC | ACC_CONSTRUCTOR, 1);
  create_method("abs", ACC_PUBLIC | ACC_ABSTRACT, 0);
  create_method("nat", ACC_PUBLIC | ACC_NATIVE, 0);
  create_method("nc", ACC_PUBLIC, 1, /* never_compile */ true);
  create_method("huge", ACC_PUBLIC, 11);
  auto* ok = create_method("ok", ACC_PUBLIC, 5);

  bp::BaselineProfile profile;
  auto selection = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 100,
      bp::Dex2oatModel{.huge_method_max = 10});

  EXPECT_EQ(selection.candidates, 1u);
  EXPECT_EQ(names_of(selection.methods), names_of({ok}));
}

TEST_F(BaselineProfileTest, topoff_stops_at_the_pool_size) {
  auto* a = create_method("a", ACC_PUBLIC, 1);
  auto* b = create_method("b", ACC_PUBLIC, 2);

  bp::BaselineProfile profile;
  auto selection = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 50, bp::Dex2oatModel{});

  EXPECT_EQ(selection.candidates, 2u);
  EXPECT_EQ(names_of(selection.methods), names_of({a, b}));
}

TEST_F(BaselineProfileTest, topoff_of_zero_selects_nothing) {
  create_method("a", ACC_PUBLIC, 1);

  bp::BaselineProfile profile;
  auto selection = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 0, bp::Dex2oatModel{});

  EXPECT_EQ(selection.candidates, 0u);
  EXPECT_TRUE(selection.methods.empty());
}

// Top-off is only a measurement aid if it is reproducible, so a tie on size
// must not resolve differently between runs. Every candidate here is the same
// size, which forces the tie-break, and it is taken on the deobfuscated
// name.
TEST_F(BaselineProfileTest, topoff_breaks_size_ties_by_deobfuscated_name) {
  // Creation order is deliberately not name order: picking by creation order
  // would select d and b.
  create_methods_in_one_class({"d", "b", "a", "c"}, {3, 3, 3, 3});

  bp::BaselineProfile profile;
  auto selection = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 2, bp::Dex2oatModel{});

  ASSERT_EQ(selection.methods.size(), 2u);
  EXPECT_EQ(names_of(selection.methods),
            (std::vector<std::string>{"LMulti;.a:()V", "LMulti;.b:()V"}));
}

// Every void one-code-unit body compiles to the same instruction, so void
// padding collapses into a single shared body under identical code folding
// where a value return needs its own. The non-void candidate is created first,
// so it sorts ahead by deobfuscated name: only the return-kind key can pass it
// over.
TEST_F(BaselineProfileTest, topoff_prefers_void_returns_over_value_returns) {
  create_object_returning_method("returns_object");
  auto* returns_void = create_method("returns_void", ACC_PUBLIC, 1);

  bp::BaselineProfile profile;
  auto selection = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 1, bp::Dex2oatModel{});

  EXPECT_EQ(selection.candidates, 2u);
  EXPECT_EQ(selection.candidates_returning_void, 1u);
  EXPECT_EQ(names_of(selection.methods), names_of({returns_void}));
  EXPECT_EQ(selection.methods_returning_void, 1u);
}

// Among candidates equal on size and return kind, the narrower frame wins. The
// wide one is created first and so sorts ahead by name; only the register key
// can pass it over.
TEST_F(BaselineProfileTest, topoff_prefers_the_narrower_frame) {
  auto* wide = create_method("wide", ACC_PUBLIC, 1);
  auto* narrow = create_method("narrow", ACC_PUBLIC, 1);
  wide->get_code()->cfg().set_registers_size(9);
  narrow->get_code()->cfg().set_registers_size(1);

  bp::BaselineProfile profile;
  auto selection = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 1, bp::Dex2oatModel{});

  EXPECT_EQ(names_of(selection.methods), names_of({narrow}));
}

// A never-compile analysis drops a method from a profile without marking it,
// so afterwards the method looks like a perfectly good padding candidate.
// Padding it back in would silently reinstate what that analysis just decided
// against, so the caller's exclusion set has to outrank eligibility.
TEST_F(BaselineProfileTest, topoff_honors_the_exclusion_set) {
  auto* rejected = create_method("rejected", ACC_PUBLIC, 1);
  auto* ok = create_method("ok", ACC_PUBLIC, 1);

  UnorderedSet<const DexMethod*> excluded;
  excluded.insert(rejected);

  bp::BaselineProfile profile;
  auto selection = bp::select_smallest_topoff_methods(
      scope(), profile, /* count */ 10, bp::Dex2oatModel{}, &excluded);

  EXPECT_EQ(selection.candidates, 1u);
  EXPECT_EQ(selection.excluded_candidates, 1u);
  EXPECT_EQ(names_of(selection.methods), names_of({ok}));
}

// Selection must not depend on hash or thread ordering. The pool here is large
// enough that the tie-break decides most of the answer.
TEST_F(BaselineProfileTest, topoff_selection_is_stable_across_runs) {
  std::vector<std::string> names;
  std::vector<uint32_t> sizes;
  for (int i = 0; i < 12; ++i) {
    names.push_back("m" + std::to_string(i));
    sizes.push_back(3);
  }
  // One strictly smaller method, which must be selected unconditionally.
  names.emplace_back("zz_smallest");
  sizes.push_back(1);
  create_methods_in_one_class(names, sizes);

  bp::BaselineProfile profile;
  auto first = names_of(bp::select_smallest_topoff_methods(scope(), profile, 5,
                                                           bp::Dex2oatModel{})
                            .methods);
  ASSERT_EQ(first.size(), 5u);
  EXPECT_NE(std::find(first.begin(), first.end(), "LMulti;.zz_smallest:()V"),
            first.end());
  for (int i = 0; i < 5; ++i) {
    EXPECT_EQ(names_of(bp::select_smallest_topoff_methods(scope(), profile, 5,
                                                          bp::Dex2oatModel{})
                           .methods),
              first);
  }
}

TEST_F(BaselineProfileTest,
       size_before_unreachable_lowering_counts_each_unreachable) {
  ClassCreator creator(DexType::make_type("LUnreachable;"));
  creator.set_super(type::java_lang_Object());
  auto* method =
      DexMethod::make_method("LUnreachable;.f:(Ljava/lang/Object;)V")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (if-nez v0 :other)
      (unreachable v1)
      (throw v1)
      (:other)
      (unreachable v2)
      (throw v2)
    )
  )"));
  method->set_deobfuscated_name(show(method));
  creator.add_method(method);
  creator.create();

  EXPECT_EQ(bp::dex2oat_code_units_before_unreachable_lowering(method),
            bp::dex2oat_code_units(method, bp::Dex2oatModel{}) +
                2 * bp::lowered_unreachable_extra_code_units());
  method->get_code()->build_cfg();
  EXPECT_EQ(bp::dex2oat_code_units_before_unreachable_lowering(method),
            bp::dex2oat_code_units(method, bp::Dex2oatModel{}) +
                2 * bp::lowered_unreachable_extra_code_units());
}

namespace {

void expect_same_profile(const bp::BaselineProfile& actual,
                         const bp::BaselineProfile& expected) {
  ASSERT_EQ(actual.methods.size(), expected.methods.size());
  for (const auto& [method, flags] : UnorderedIterable(expected.methods)) {
    auto it = actual.methods.find(method);
    ASSERT_NE(it, actual.methods.end()) << show(method);
    EXPECT_EQ(it->second.hot, flags.hot) << show(method);
    EXPECT_EQ(it->second.startup, flags.startup) << show(method);
    EXPECT_EQ(it->second.post_startup, flags.post_startup) << show(method);
  }
  EXPECT_EQ(actual.classes, expected.classes);
  EXPECT_EQ(actual.startup_classes, expected.startup_classes);
  EXPECT_EQ(actual.startup_class_methods, expected.startup_class_methods);
  EXPECT_EQ(actual.unmatched_classes, expected.unmatched_classes);
  EXPECT_EQ(actual.mark, expected.mark);
}

// Builds the profiles of one config that sets include_all_startup_classes.
std::tuple<bp::BaselineProfile, UnorderedMap<std::string, bp::BaselineProfile>>
get_profiles_with_startup_classes(
    const Scope& scope,
    const std::string& config_name,
    bool use_final_redex_generated_profile,
    const std::vector<std::string>& coldstart_classes,
    const bp::Dex2oatModel& dex2oat = bp::Dex2oatModel{},
    const method_profiles::MethodProfiles& method_profiles = {}) {
  bp::BaselineProfileConfig config{};
  config.options.include_all_startup_classes = true;
  config.options.use_final_redex_generated_profile =
      use_final_redex_generated_profile;
  bp::BaselineProfileConfigMap configs{{config_name, config}};
  return bp::get_baseline_profiles(scope, configs, method_profiles,
                                   coldstart_classes, dex2oat);
}

} // namespace

TEST_F(BaselineProfileTest, default_accessor_matches_plural_with_many_configs) {
  auto* profiled = create_method("profiled", ACC_PUBLIC | ACC_STATIC, 3);
  auto* below_threshold = create_method("below", ACC_PUBLIC | ACC_STATIC, 3);
  auto* coldstart = create_method("coldstart", ACC_PUBLIC | ACC_STATIC, 3);
  auto* huge = create_method("huge", ACC_PUBLIC | ACC_STATIC, 11);
  auto* after_marker = create_method("after", ACC_PUBLIC | ACC_STATIC, 3);
  auto* forced_hot = create_method("forcedHot", ACC_PUBLIC | ACC_NATIVE, 0);
  auto* forced_startup =
      create_method("forcedStartup", ACC_PUBLIC | ACC_STATIC, 3);
  forced_hot->rstate.set_force_hot_in_baseline_profile();
  forced_startup->rstate.set_force_startup_in_baseline_profile();
  auto* missing = DexMethod::make_method("LMissing;.missing:()V");
  const std::vector<std::string> coldstart_classes{
      show(profiled->get_class()), show(coldstart->get_class()),
      show(huge->get_class()),     "LUnknown;",
      "LColdStart20PctEnd;",       show(after_marker->get_class())};

  for (const auto& interaction_id :
       {"ColdStart", "manual_hot", "manual_startup", "manual_post_startup"}) {
    SCOPED_TRACE(interaction_id);
    auto profiles = method_profiles::MethodProfiles::initialize(
        interaction_id,
        {{profiled, method_profiles::Stats{100, 10}},
         {below_threshold, method_profiles::Stats{50, 10}},
         {missing, method_profiles::Stats{100, 10}},
         {forced_hot, method_profiles::Stats{100, 10}}});
    for (bool use_final : {false, true}) {
      SCOPED_TRACE(use_final);
      for (bool include_startup : {false, true}) {
        SCOPED_TRACE(include_startup);
        bp::BaselineProfileConfig config{};
        config.options.use_final_redex_generated_profile = use_final;
        config.options.include_all_startup_classes = include_startup;
        config.interaction_configs["ColdStart"].startup = true;
        bp::BaselineProfileConfigMap configs{
            {bp::DEFAULT_BASELINE_PROFILE_CONFIG_NAME, config}};
        config.options.use_final_redex_generated_profile = true;
        config.options.include_all_startup_classes = true;
        config.interaction_configs["ColdStart"].threshold = 0;
        for (size_t i = 0; i < 22; ++i) {
          configs.emplace("other" + std::to_string(i), config);
        }
        // One config with its own threshold, to tell the profiles apart.
        configs.at("other1").interaction_configs["ColdStart"].threshold = 60;
        const bp::Dex2oatModel dex2oat{.huge_method_max = 10};
        auto [expected, final_profiles] = bp::get_baseline_profiles(
            scope(), configs, profiles, coldstart_classes, dex2oat);
        auto actual = bp::get_default_baseline_profile(
            scope(), configs, profiles, coldstart_classes, dex2oat);
        expect_same_profile(actual, expected);
        EXPECT_EQ(final_profiles.size(), use_final ? 23 : 22);
        if (use_final) {
          expect_same_profile(
              final_profiles.at(bp::DEFAULT_BASELINE_PROFILE_CONFIG_NAME),
              expected);
        }
        EXPECT_TRUE(actual.methods.at(forced_hot).hot);
        EXPECT_TRUE(actual.methods.at(forced_startup).startup);
        EXPECT_EQ(actual.methods.count(huge), 0);
        EXPECT_EQ(actual.methods.count(after_marker), 0);
        EXPECT_EQ(actual.methods.count(coldstart),
                  use_final && include_startup);
        if (std::string(interaction_id) == "ColdStart") {
          EXPECT_EQ(actual.methods.count(below_threshold), 0);
          EXPECT_EQ(actual.classes.count(type_class(profiled->get_class())), 1);
          EXPECT_EQ(final_profiles.at("other0").methods.count(below_threshold),
                    1);
          EXPECT_EQ(final_profiles.at("other1").methods.count(below_threshold),
                    0);
          // Selected by the profile, not only added as a startup class,
          // which would not set the startup flag.
          EXPECT_TRUE(final_profiles.at("other1").methods.at(profiled).startup);
        }
      }
    }
  }
}

TEST_F(BaselineProfileTest,
       default_accessor_without_default_keeps_forced_flags) {
  auto* method = create_method("forced", ACC_PUBLIC | ACC_STATIC, 3);
  method->rstate.set_force_hot_in_baseline_profile();
  method->rstate.set_force_startup_in_baseline_profile();
  bp::BaselineProfileConfig config{};
  config.options.use_final_redex_generated_profile = true;
  config.options.include_all_startup_classes = true;
  bp::BaselineProfileConfigMap configs{{"other", config}};
  method_profiles::MethodProfiles profiles;
  const bp::Dex2oatModel dex2oat{.huge_method_max = 10};
  auto [expected, final_profiles] = bp::get_baseline_profiles(
      scope(), configs, profiles, {show(method->get_class())}, dex2oat);
  auto actual = bp::get_default_baseline_profile(
      scope(), configs, profiles, {show(method->get_class())}, dex2oat);
  expect_same_profile(actual, expected);
  EXPECT_EQ(final_profiles.size(), 1);
  EXPECT_EQ(actual.methods.size(), 1);
  EXPECT_TRUE(actual.methods.at(method).hot);
  EXPECT_TRUE(actual.methods.at(method).startup);
  EXPECT_TRUE(actual.classes.empty());
}

TEST_F(BaselineProfileTest, startup_classes_up_to_the_marker) {
  auto* first = create_method("first", ACC_PUBLIC | ACC_STATIC, 3);
  auto* second = create_method("second", ACC_PUBLIC | ACC_STATIC, 3);
  auto* after = create_method("after", ACC_PUBLIC | ACC_STATIC, 3);
  auto [_, profiles] = get_profiles_with_startup_classes(
      scope(), "betamap", /* use_final_redex_generated_profile */ true,
      {show(first->get_class()), "LUnknown;", show(second->get_class()),
       "LColdStart20PctEnd;", show(after->get_class())});
  const auto& profile = profiles.at("betamap");
  EXPECT_EQ(profile.startup_class_methods, 2);
  EXPECT_TRUE(profile.methods.at(first).hot);
  EXPECT_FALSE(profile.methods.at(first).startup);
  EXPECT_TRUE(profile.methods.at(second).hot);
  EXPECT_EQ(profile.methods.count(after), 0);
  EXPECT_EQ(profile.classes.count(type_class(first->get_class())), 1);
  EXPECT_EQ(profile.classes.count(type_class(after->get_class())), 0);
  EXPECT_EQ(profile.startup_classes.size(), 2);
}

// A startup class outside the scope, such as one a pass merged into its
// subclass, still has a definition but is not in the app: neither it nor its
// methods enter the profile.
TEST_F(BaselineProfileTest, startup_classes_only_from_the_scope) {
  auto* in_scope = create_method("in_scope", ACC_PUBLIC | ACC_STATIC, 3);
  auto* removed = create_method("removed", ACC_PUBLIC | ACC_STATIC, 3);
  Scope scope{type_class(in_scope->get_class())};
  auto [_, profiles] = get_profiles_with_startup_classes(
      scope, "betamap", /* use_final_redex_generated_profile */ true,
      {show(in_scope->get_class()), show(removed->get_class())},
      bp::Dex2oatModel{.registers_allocated = true});
  const auto& profile = profiles.at("betamap");
  EXPECT_EQ(profile.methods.count(in_scope), 1);
  EXPECT_EQ(profile.methods.count(removed), 0);
  EXPECT_EQ(profile.classes.count(type_class(removed->get_class())), 0);
  EXPECT_EQ(profile.startup_class_methods, 1);
}

TEST_F(BaselineProfileTest, startup_classes_skip_uncompilable_methods) {
  auto* clinit = create_method("<clinit>", ACC_STATIC | ACC_CONSTRUCTOR, 3);
  auto* never = create_method("never", ACC_PUBLIC | ACC_STATIC, 3,
                              /* never_compile */ true);
  auto* huge = create_method("huge", ACC_PUBLIC | ACC_STATIC, 11);
  auto* fits = create_method("fits", ACC_PUBLIC | ACC_STATIC, 10);
  auto [_, profiles] = get_profiles_with_startup_classes(
      scope(), "betamap", /* use_final_redex_generated_profile */ true,
      {show(clinit->get_class()), show(never->get_class()),
       show(huge->get_class()), show(fits->get_class())},
      bp::Dex2oatModel{.huge_method_max = 10});
  const auto& profile = profiles.at("betamap");
  EXPECT_EQ(profile.startup_class_methods, 1);
  EXPECT_EQ(profile.methods.count(fits), 1);
  EXPECT_EQ(profile.methods.size(), 1);
  EXPECT_EQ(profile.classes.size(), 4);
}

TEST_F(BaselineProfileTest, startup_classes_keep_existing_flags) {
  auto* method = create_method("startup", ACC_PUBLIC | ACC_STATIC, 3);
  auto method_profiles = method_profiles::MethodProfiles::initialize(
      "manual_startup", {{method, method_profiles::Stats{}}});
  auto [_, profiles] = get_profiles_with_startup_classes(
      scope(), "betamap", /* use_final_redex_generated_profile */ true,
      {show(method->get_class())}, bp::Dex2oatModel{}, method_profiles);
  const auto& profile = profiles.at("betamap");
  EXPECT_EQ(profile.startup_class_methods, 0);
  EXPECT_FALSE(profile.methods.at(method).hot);
  EXPECT_TRUE(profile.methods.at(method).startup);
}

TEST_F(BaselineProfileTest, startup_classes_only_in_profiles_redex_writes) {
  // The default profile gets the startup classes only when Redex writes it,
  // that is, with use_final_redex_generated_profile.
  auto* method = create_method("m", ACC_PUBLIC | ACC_STATIC, 3);
  for (bool use_final : {true, false}) {
    SCOPED_TRACE(use_final);
    auto [default_profile, profiles] = get_profiles_with_startup_classes(
        scope(), bp::DEFAULT_BASELINE_PROFILE_CONFIG_NAME, use_final,
        {show(method->get_class())});
    EXPECT_EQ(default_profile.methods.count(method), use_final ? 1 : 0);
    EXPECT_EQ(profiles.size(), use_final ? 1 : 0);
  }
  // A config without include_all_startup_classes gets none.
  bp::BaselineProfileConfig config{};
  config.options.use_final_redex_generated_profile = true;
  bp::BaselineProfileConfigMap configs{
      {bp::DEFAULT_BASELINE_PROFILE_CONFIG_NAME, config}};
  auto profile = bp::get_default_baseline_profile(
      scope(), configs, method_profiles::MethodProfiles{},
      {show(method->get_class())}, bp::Dex2oatModel{});
  EXPECT_EQ(profile.methods.count(method), 0);
}

TEST_F(BaselineProfileTest, dex2oat_compiles_requested_compilable_methods) {
  auto* hot = create_method("hot", ACC_PUBLIC | ACC_STATIC, 3);
  auto* startup = create_method("startup", ACC_PUBLIC | ACC_STATIC, 3);
  auto* post_startup = create_method("post", ACC_PUBLIC | ACC_STATIC, 3);
  auto* clinit = create_method("<clinit>", ACC_STATIC | ACC_CONSTRUCTOR, 3);
  auto* huge = create_method("huge", ACC_PUBLIC | ACC_STATIC, 11);
  auto* absent = create_method("absent", ACC_PUBLIC | ACC_STATIC, 3);
  bp::BaselineProfile profile;
  profile.methods[hot].hot = true;
  profile.methods[startup].startup = true;
  profile.methods[post_startup].post_startup = true;
  profile.methods[clinit].hot = true;
  profile.methods[huge].hot = true;
  EXPECT_TRUE(bp::dex2oat_compiles(profile, hot,
                                   bp::Dex2oatModel{.huge_method_max = 10}));
  EXPECT_TRUE(bp::dex2oat_compiles(profile, startup,
                                   bp::Dex2oatModel{.huge_method_max = 10}));
  EXPECT_FALSE(bp::dex2oat_compiles(profile, post_startup,
                                    bp::Dex2oatModel{.huge_method_max = 10}));
  EXPECT_FALSE(bp::dex2oat_compiles(profile, clinit,
                                    bp::Dex2oatModel{.huge_method_max = 10}));
  EXPECT_FALSE(bp::dex2oat_compiles(profile, huge,
                                    bp::Dex2oatModel{.huge_method_max = 10}));
  EXPECT_FALSE(bp::dex2oat_compiles(profile, absent,
                                    bp::Dex2oatModel{.huge_method_max = 10}));
  // The same from flags and already computed facts.
  EXPECT_TRUE(bp::dex2oat_compiles(
      profile.methods.at(startup),
      bp::compute_dex2oat_facts(startup,
                                bp::Dex2oatModel{.huge_method_max = 10})));
  EXPECT_FALSE(bp::dex2oat_compiles(
      profile.methods.at(post_startup),
      bp::compute_dex2oat_facts(post_startup,
                                bp::Dex2oatModel{.huge_method_max = 10})));
  EXPECT_FALSE(
      bp::dex2oat_compiles(profile.methods.at(huge),
                           bp::compute_dex2oat_facts(
                               huge, bp::Dex2oatModel{.huge_method_max = 10})));
}
