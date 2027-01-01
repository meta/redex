/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <algorithm>
#include <optional>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "Creators.h"
#include "DexAnnotation.h"
#include "IRAssembler.h"
#include "RedexTest.h"
#include "StableClassKey.h"
#include "TypeUtil.h"

using namespace stable_class_key;

namespace {

// Methods are IR assembler strings.
struct ClassSpec {
  std::string name;
  std::string super{"Ljava/lang/Object;"};
  std::vector<std::string> interfaces;
  // Field descriptor and access.
  std::vector<std::pair<std::string, DexAccessFlags>> fields;
  std::vector<std::string> methods;
  DexAccessFlags access{ACC_PUBLIC | ACC_FINAL};
  // `EnclosingMethod` value.
  std::optional<std::string> enclosing_method;
  // `InnerClass` name; an empty string stands for null (anonymous).
  std::optional<std::string> inner_class;
  // `EnclosingClass` value.
  std::optional<std::string> enclosing_class;
  // A Kotlin `@Metadata` with this `mv`, the metadata version as kotlinc
  // writes it: an `int[]`.
  std::optional<std::vector<int>> metadata_mv;
};

std::unique_ptr<DexEncodedValue> int_value(int v) {
  auto value = DexEncodedValue::zero_for_type(type::_int());
  value->value(v);
  return value;
}

// A name with a different value in each field.
StableName sample_name() {
  StableName name;
  name.prefix = "com/x/Feed";
  name.body = 0x0123456789abcdefULL;
  name.kind = Kind::ANONYMOUS;
  name.site = 0x89abcdefU;
  name.host = 0xfedcba9876543210ULL;
  for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
    name.sketch[j] = static_cast<uint8_t>(j * 37);
  }
  return name;
}

DexClass* make_class(const ClassSpec& spec) {
  auto* type = DexType::make_type(spec.name);
  ClassCreator cc(type);
  auto* super = DexType::make_type(spec.super);
  cc.set_super(super);
  cc.set_access(spec.access);
  for (const auto& i : spec.interfaces) {
    auto* interface = DexType::make_type(i);
    cc.add_interface(interface);
  }
  for (const auto& [f, access] : spec.fields) {
    auto* ref = DexField::make_field(f);
    auto* field = ref->make_concrete(access);
    cc.add_field(field);
  }
  for (const auto& m : spec.methods) {
    auto* method = assembler::method_from_string(m);
    cc.add_method(method);
  }
  auto* cls = cc.create();
  auto set = std::make_unique<DexAnnotationSet>();
  if (spec.enclosing_method) {
    auto anno = std::make_unique<DexAnnotation>(
        type::dalvik_annotation_EnclosingMethod(), DAV_SYSTEM);
    auto* enclosing = DexMethod::make_method(*spec.enclosing_method);
    anno->add_element("value",
                      std::make_unique<DexEncodedValueMethod>(enclosing));
    set->add_annotation(std::move(anno));
  }
  if (spec.enclosing_class) {
    auto anno = std::make_unique<DexAnnotation>(
        type::dalvik_annotation_EnclosingClass(), DAV_SYSTEM);
    anno->add_element("value",
                      std::make_unique<DexEncodedValueType>(
                          DexType::make_type(*spec.enclosing_class)));
    set->add_annotation(std::move(anno));
  }
  if (spec.inner_class) {
    auto anno = std::make_unique<DexAnnotation>(
        type::dalvik_annotation_InnerClass(), DAV_SYSTEM);
    anno->add_element("accessFlags", int_value(0));
    if (spec.inner_class->empty()) {
      anno->add_element("name",
                        std::make_unique<DexEncodedValueBit>(DEVT_NULL, false));
    } else {
      const auto* inner_name = DexString::make_string(*spec.inner_class);
      anno->add_element("name",
                        std::make_unique<DexEncodedValueString>(inner_name));
    }
    set->add_annotation(std::move(anno));
  }
  if (spec.metadata_mv) {
    auto* metadata = DexType::make_type("Lkotlin/Metadata;");
    auto anno = std::make_unique<DexAnnotation>(metadata, DAV_RUNTIME);
    auto* versions = new DexEncodedValueArray::Storage();
    for (int v : *spec.metadata_mv) {
      versions->push_back(int_value(v));
    }
    anno->add_element("mv", std::make_unique<DexEncodedValueArray>(versions));
    set->add_annotation(std::move(anno));
  }
  if (set->size() > 0) {
    EXPECT_TRUE(cls->attach_annotation_set(std::move(set)));
  }
  return cls;
}

// A javac-style anonymous `Runnable` whose `run()` calls `Log.d(str)`; its
// enclosing method is `Outer.start()` unless given.
ClassSpec runnable(const std::string& name,
                   const std::string& str = "done",
                   const std::string& site = "start") {
  ClassSpec spec;
  spec.name = name;
  spec.interfaces = {"Ljava/lang/Runnable;"};
  spec.fields = {{name + ".this$0:LOuter;", ACC_FINAL | ACC_SYNTHETIC}};
  spec.methods = {R"((method (public constructor) ")" + name +
                      R"(.<init>:(LOuter;)V"
        ((load-param-object v0) (load-param-object v1)
         (iput-object v1 v0 ")" +
                      name + R"(.this$0:LOuter;")
         (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
         (return-void))))",
                  R"((method (public) ")" + name + R"(.run:()V"
        ((load-param-object v0)
         (.pos:dbg_0 ")" +
                      name + R"(.run:()V" "Outer.java" 12)
         (const-string ")" +
                      str + R"(")
         (move-result-pseudo-object v1)
         (invoke-static (v1) "Lcom/a/Log;.d:(Ljava/lang/String;)V")
         (return-void))))"};
  spec.enclosing_method = "LOuter;." + site + ":()V";
  spec.inner_class = "";
  return spec;
}

// A D8 lambda class whose `run()` calls the static method `target`
// (`LHost;.lambda$f$0`).
ClassSpec d8_lambda(const std::string& name, const std::string& target) {
  ClassSpec s;
  s.name = name;
  s.access = ACC_PUBLIC | ACC_FINAL | ACC_SYNTHETIC;
  s.interfaces = {"Ljava/lang/Runnable;"};
  s.methods = {R"((method (public) ")" + name + R"(.run:()V"
        ((load-param-object v0) (invoke-static () ")" +
               target + R"(:()V") (return-void))))"};
  return s;
}

class StableClassKeyTest : public RedexTest {
 protected:
  // Stable names of `specs`, all in one scope, in order.
  std::vector<StableName> names(const std::vector<ClassSpec>& specs) {
    Scope scope;
    for (const auto& s : specs) {
      scope.push_back(make_class(s));
    }
    return names_of(scope, specs.size());
  }

  std::vector<StableName> names_of(const Scope& scope, size_t count) {
    Renderer renderer(scope);
    std::vector<StableName> out;
    for (size_t i = 0; i < count; ++i) {
      auto name = compute(renderer, scope[i]);
      EXPECT_TRUE(name) << show(scope[i]);
      out.push_back(name.value_or(StableName{}));
    }
    return out;
  }

  std::string rendering(const ClassSpec& spec) {
    Scope scope{make_class(spec)};
    return Renderer(scope).render(scope[0]).text;
  }
};

} // namespace

TEST_F(StableClassKeyTest, ordinal_prefix) {
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$1;"), "com/x/Feed");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$1Local;"), "com/x/Feed");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$bind$1;"), "com/x/Feed$bind");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$bind$1$1;"), "com/x/Feed$bind");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$$ExternalSyntheticLambda3;"),
            "com/x/Feed$");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$run$1$WhenMappings;"),
            "com/x/Feed$run");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$$InternalSyntheticOutline0;"),
            "com/x/Feed$");
  // Names a developer chose, even when they end in a digit.
  EXPECT_EQ(ordinal_prefix("Lcom/x/Http2;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$Mp4;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$ExternalSyntheticThing;"),
            std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x2/Feed;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("com/x/Feed$1"), std::nullopt);
  // The simple name's first segment, even when it starts with `$`.
  EXPECT_EQ(ordinal_prefix("L$1;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/$1;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/$Feed$1;"), "com/x/$Feed");
  // The rule goes by spelling: a name a developer spells like D8's counts.
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$MyExternalSynthetic2;"), "com/x/Feed");
  // A stable name's suffix is not part of the class name.
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$ExternalSyntheticBar#abc2;"),
            std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed#abc2;"), std::nullopt);
}

// kotlinc names a nested lambda after its outer lambda's method, so adding a
// lambda before the outer one changes the inner lambda's name too.
TEST_F(StableClassKeyTest, nested_lambda_names_lose_every_number) {
  EXPECT_EQ(normalize_member_name("onCreate$lambda$2$lambda$1"),
            "onCreate$lambda$#$lambda$#");
  EXPECT_EQ(normalize_member_name("onCreate$lambda$3$lambda$1"),
            normalize_member_name("onCreate$lambda$2$lambda$1"));
  EXPECT_EQ(normalize_member_name("observeStartup$lambda$8$lambda$7$lambda$6"),
            "observeStartup$lambda$#$lambda$#$lambda$#");
  EXPECT_EQ(normalize_member_name("onCreate$lambda-2$lambda-1"),
            "onCreate$lambda-#$lambda-#");
  EXPECT_EQ(
      normalize_member_name("Nav$lambda$22$lambda$3$NavKt__Nav", "NavKt__Nav"),
      "Nav$lambda$#$lambda$#");
  // Digits of a method's own name are not a lambda number.
  EXPECT_EQ(normalize_member_name("bind2$lambda$1"), "bind2$lambda$#");
}

TEST_F(StableClassKeyTest, normalize_member_name) {
  EXPECT_EQ(normalize_member_name("lambda$bind$3"), "lambda$bind$#");
  // D8's suffix names the member's own class, `/` spelled `-`.
  EXPECT_EQ(normalize_member_name("lambda$bind$3$Feed", "Feed"),
            "lambda$bind$#");
  EXPECT_EQ(normalize_member_name("lambda$bind$0$com-x-Outer$Inner",
                                  "com/x/Outer$Inner"),
            "lambda$bind$#");
  EXPECT_EQ(
      normalize_member_name("lambda$bind$0$com-x-Outer$1", "com/x/Outer$1"),
      "lambda$bind$#");
  EXPECT_EQ(normalize_member_name("lambda$bind$3$Feed", "Other"),
            "lambda$bind$3$Feed");
  EXPECT_EQ(normalize_member_name("bind$lambda$2"), "bind$lambda$#");
  EXPECT_EQ(normalize_member_name("bind$lambda-2"), "bind$lambda-#");
  EXPECT_EQ(normalize_member_name("access$100"), "access$#");
  EXPECT_EQ(normalize_member_name("$r8$lambda$aB9_x"), "$r8$lambda$#");
  // A suffix that would leave no numbered name stays: in `Feed$1`,
  // `lambda$Feed$1` is the first lambda of `Feed`.
  EXPECT_EQ(normalize_member_name("lambda$Feed$1", "Feed$1"), "lambda$Feed$#");
  // kotlinc's lambda of a multifile class part names the part's simple name.
  EXPECT_EQ(normalize_member_name("NavDisplay$lambda$22$NavDisplayKt__Nav",
                                  "NavDisplayKt__Nav"),
            "NavDisplay$lambda$#");
  EXPECT_EQ(
      normalize_member_name("NavDisplay$lambda$22$NavDisplayKt__Nav", "Other"),
      "NavDisplay$lambda$22$NavDisplayKt__Nav");
  // A Kotlin module suffix names the build module, which differs between
  // builds of unchanged code; Redex replaces it on instance methods only.
  auto instance = [](std::string_view) { return MethodKind::INSTANCE; };
  auto of_static = [](std::string_view) { return MethodKind::STATIC; };
  EXPECT_EQ(normalize_member_name("getItems$ui_graphics", {}, instance),
            "getItems$MOD");
  EXPECT_EQ(normalize_member_name("getItems$example_androidx_compose_ui", {},
                                  instance),
            "getItems$MOD");
  // A lifted local function is static: its two names stay apart.
  EXPECT_EQ(normalize_member_name("fling_Q1$toOffset", {}, of_static),
            "fling_Q1$toOffset");
  EXPECT_NE(normalize_member_name("fling_Q1$toOffset", {}, of_static),
            normalize_member_name("fling_Q1$toVelocity", {}, of_static));
  // If the method kind is unknown, keep the possible module suffix.
  EXPECT_EQ(normalize_member_name("getItems$ui_graphics"),
            "getItems$ui_graphics");
  EXPECT_EQ(normalize_member_name(
                "getItems$ui_graphics", {},
                [](std::string_view) { return MethodKind::UNKNOWN; }),
            "getItems$ui_graphics");
  // A static helper follows its member's kind: here `draw$ui_graphics` is an
  // instance method.
  auto member_is_instance = [](std::string_view n) {
    return n == "draw$ui_graphics" || n == "draw$other_module" ||
                   n == "getBar$ui_graphics" || n == "getBar$other_module"
               ? MethodKind::INSTANCE
               : MethodKind::STATIC;
  };
  EXPECT_EQ(normalize_member_name("foo$default", {}, member_is_instance),
            "foo$default");
  EXPECT_EQ(
      normalize_member_name("draw$ui_graphics$default", {}, member_is_instance),
      "draw$MOD$default");
  EXPECT_EQ(normalize_member_name("draw$other_module$default", {},
                                  member_is_instance),
            "draw$MOD$default");
  EXPECT_NE(normalize_member_name("draw$default", {}, member_is_instance),
            normalize_member_name("draw$ui_graphics$default", {},
                                  member_is_instance));
  EXPECT_EQ(normalize_member_name("getBar$ui_graphics$annotations", {},
                                  member_is_instance),
            "getBar$MOD$annotations");
  EXPECT_EQ(normalize_member_name("getBar$other_module$annotations", {},
                                  member_is_instance),
            "getBar$MOD$annotations");
  EXPECT_EQ(normalize_member_name("getBar$annotations", {}, member_is_instance),
            "getBar$annotations");
  // A lifted local function's default-argument wrapper: its member is static.
  EXPECT_EQ(normalize_member_name("fling_Q1$toOffset$default", {},
                                  member_is_instance),
            "fling_Q1$toOffset$default");
  // kotlinc's static `$suspendImpl` of an open suspend member.
  EXPECT_EQ(normalize_member_name("collect$suspendImpl", {}, of_static),
            "collect$suspendImpl");
  EXPECT_EQ(normalize_member_name("foo$1", {}, instance), "foo$1");
  // A synthetic member's head is not a module suffix.
  EXPECT_EQ(normalize_member_name("access$release", {}, instance),
            "access$release");
  EXPECT_EQ(normalize_member_name("lambda$bind", {}, instance), "lambda$bind");
  EXPECT_EQ(normalize_member_name("run"), "run");
}

TEST_F(StableClassKeyTest, is_numbered_synthetic_member) {
  EXPECT_TRUE(is_numbered_synthetic_member("lambda$bind$3"));
  EXPECT_TRUE(is_numbered_synthetic_member("lambda$bind$3$Feed", "Feed"));
  EXPECT_TRUE(is_numbered_synthetic_member("lambda$bind$0$com-x-Outer$1",
                                           "com/x/Outer$1"));
  EXPECT_TRUE(is_numbered_synthetic_member("bind$lambda$2"));
  EXPECT_TRUE(is_numbered_synthetic_member("bind$lambda-2"));
  EXPECT_TRUE(is_numbered_synthetic_member("access$000"));
  EXPECT_TRUE(is_numbered_synthetic_member("$r8$lambda$aB9_x"));
  EXPECT_FALSE(is_numbered_synthetic_member("run"));
  EXPECT_FALSE(is_numbered_synthetic_member("getItems$feed_release"));
  EXPECT_FALSE(is_numbered_synthetic_member("lambda$bind$3$Feed", "Other"));
}

TEST_F(StableClassKeyTest, parse_rejects_an_empty_prefix_and_other_kinds) {
  auto text = names({runnable("Lcom/x/Feed$1;")})[0].descriptor();
  ASSERT_TRUE(StableName::parse_descriptor(text));
  auto suffix = text.substr(text.find('#'));
  EXPECT_FALSE(StableName::parse_descriptor("L" + suffix));
  // Prefixes no class name can start with, such as an alternation of
  // descriptors in a regular-expression row.
  for (const auto* prefix :
       {"com/x/Named;|Lcom/x/Outer", "com//x/Feed", "/com/x/Feed", "com/x/",
        "com.x.Feed", "com/x/(Feed|Other)", "com/x/Feed:Other",
        "com/x/Feed Other"}) {
    EXPECT_FALSE(
        StableName::parse_descriptor(std::string("L") + prefix + suffix))
        << prefix;
  }
  EXPECT_TRUE(StableName::parse_descriptor("Lcom/x-y/Feed_1$bind$" + suffix));
  auto other_kind = text;
  other_kind[text.find('#') + 1 + 13] = 'z';
  EXPECT_FALSE(StableName::parse_descriptor(other_kind));
}

// Prefixes keep their bytes: one from a ProGuard map can hold `!` (a Kotlin
// class named `Feed!` with backticks), and one from a dex holds U+10400 as two
// 3-byte surrogates. Each round-trips.
TEST_F(StableClassKeyTest, prefixes_the_writer_takes_round_trip) {
  const std::string supplementary = "\xed\xa0\x81\xed\xb0\x80";
  EXPECT_EQ(ordinal_prefix("Lp/Feed!$bind$1;"), "p/Feed!$bind");
  auto numbered = "L" + supplementary + "$1;";
  EXPECT_EQ(ordinal_prefix(numbered), supplementary);
  for (const auto& prefix : {std::string("p/Feed!$bind"), supplementary,
                             "p/" + supplementary + "$bind"}) {
    auto n = sample_name();
    n.prefix = prefix;
    EXPECT_EQ(StableName::parse_descriptor(n.descriptor()), n) << prefix;
  }
}

TEST_F(StableClassKeyTest, form_and_round_trip) {
  auto n = names({runnable("Lcom/x/Feed$1;")})[0];
  auto s = n.str();
  EXPECT_EQ(s.rfind("com/x/Feed#", 0), 0u) << s;
  EXPECT_EQ(s.size(), std::string("com/x/Feed#").size() + SUFFIX_WIDTH);
  EXPECT_EQ(SUFFIX_WIDTH, 86u);
  for (char c : s.substr(s.find('#') + 1)) {
    EXPECT_TRUE((c >= 'a' && c <= 'z') || (c >= '2' && c <= '7')) << s;
  }
  EXPECT_EQ(n.descriptor(), "L" + s + ";");
  EXPECT_EQ(StableName::parse_descriptor(n.descriptor()), n);
  EXPECT_EQ(StableName::parse_descriptor(s), std::nullopt);
  auto upper = n.descriptor();
  upper[upper.size() - 2] = 'A';
  EXPECT_EQ(StableName::parse_descriptor(upper), std::nullopt);
  EXPECT_EQ(StableName::parse_descriptor("Lcom/x/Feed#abc;"), std::nullopt);
}

// Each field in place, most significant bit first, and each kind's letter.
TEST_F(StableClassKeyTest, form_is_fixed) {
  EXPECT_EQ(sample_name().str(),
            "com/x/Feed#aci2fm6e2xtpp"
            "a"
            "ce2xtpp"
            "p5xf2tb3fimqq"
            "aabfjjxzjoo6amue24uxxtqqmk2qownl7zajfzjxrhoc44gdcvt3");
  for (auto [kind, letter] :
       {std::pair{Kind::D8_LAMBDA, 'd'}, std::pair{Kind::KOTLIN, 'k'},
        std::pair{Kind::ANONYMOUS, 'a'}, std::pair{Kind::OTHER, 'o'}}) {
    auto n = sample_name();
    n.kind = kind;
    auto s = n.str();
    EXPECT_EQ(s[s.find('#') + 1 + BODY_WIDTH], letter);
    EXPECT_EQ(StableName::parse_descriptor(n.descriptor()), n);
  }
}

TEST_F(StableClassKeyTest, similarity_is_the_fraction_of_equal_slots) {
  auto n = sample_name();
  EXPECT_EQ(n.similarity(n), 1.0);
  auto one_slot = n;
  one_slot.sketch[5] ^= 1;
  EXPECT_EQ(n.similarity(one_slot), 31.0 / 32);
  auto half = n;
  for (size_t j = 0; j < SKETCH_SLOTS; j += 2) {
    half.sketch[j] ^= 1;
  }
  EXPECT_EQ(n.similarity(half), 0.5);
  auto none = n;
  for (auto& slot : none.sketch) {
    slot ^= 1;
  }
  EXPECT_EQ(n.similarity(none), 0.0);
}

TEST_F(StableClassKeyTest, no_name_without_ordinal) {
  Scope scope{make_class(runnable("LOuter$Inner;"))};
  EXPECT_EQ(compute(Renderer(scope), scope[0]), std::nullopt);
}

// javac numbers anonymous classes by position: a class inserted before
// `Outer$1` makes it `Outer$2`. The dex name changes; the stable name stays.
TEST_F(StableClassKeyTest, renumbering_keeps_the_name) {
  auto n = names({runnable("LOuter$1;"), runnable("LOuter$2;")});
  EXPECT_EQ(n[0], n[1]);
}

// javac numbers a nested anonymous class after its parent: `Outer$1$1`, created
// in `Outer$1.run()`, has the field `this$1:LOuter$1;` and the
// `EnclosingMethod` `Outer$1.run`. A class inserted before the parent makes it
// `Outer$2` and the child `Outer$2$1`; the child's stable name stays.
TEST_F(StableClassKeyTest,
       nested_anonymous_class_keeps_its_name_when_its_parent_renumbers) {
  // The anonymous `Runnable` `child` in `parent.run()`, which runs `parent`.
  auto nested = [](const std::string& parent, const std::string& child) {
    auto field = child + ".this$1:" + parent;
    ClassSpec s;
    s.name = child;
    s.interfaces = {"Ljava/lang/Runnable;"};
    s.fields = {{field, ACC_FINAL | ACC_SYNTHETIC}};
    s.methods = {R"((method (public constructor) ")" + child + ".<init>:(" +
                     parent +
                     R"()V"
        ((load-param-object v0) (load-param-object v1)
         (iput-object v1 v0 ")" +
                     field + R"(")
         (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
         (return-void))))",
                 R"((method (public) ")" + child + R"(.run:()V"
        ((load-param-object v0)
         (iget-object v0 ")" +
                     field + R"(")
         (move-result-pseudo-object v1)
         (invoke-virtual (v1) ")" +
                     parent + R"(.run:()V")
         (return-void))))"};
    s.enclosing_method = parent + ".run:()V";
    s.inner_class = "";
    return s;
  };
  ClassSpec outer;
  outer.name = "LOuter;";
  outer.methods = {R"((method (public) "LOuter;.start:()V"
        ((load-param-object v0) (return-void))))"};
  auto* outer_class = make_class(outer);
  auto child_name = [&](const std::string& parent, const std::string& child) {
    auto* parent_class = make_class(runnable(parent));
    Scope scope{make_class(nested(parent, child)), parent_class, outer_class};
    return names_of(scope, 1)[0];
  };
  auto first = child_name("LOuter$1;", "LOuter$1$1;");
  auto renumbered = child_name("LOuter$2;", "LOuter$2$1;");
  EXPECT_EQ(first.prefix, "Outer");
  EXPECT_EQ(first, renumbered);
}

// Positions, debug entries and source blocks are left out: code that moved to
// other lines keeps its name.
TEST_F(StableClassKeyTest, positions_and_debug_entries_do_not_matter) {
  auto moved = runnable("LOuter$2;");
  auto& run = moved.methods[1];
  const std::string line = R"("Outer.java" 12))";
  auto at = run.find(line);
  ASSERT_NE(at, std::string::npos);
  run.replace(at, line.size(),
              R"("Outer.java" 40) (.dbg DBG_SET_PROLOGUE_END))"
              R"( (.src_block "LOuter$2;.run:()V" 0 (1.0 1.0)))"
              R"( (.pos:dbg_1 "LOuter$2;.run:()V" "Outer.java" 41))");
  auto n = names({runnable("LOuter$1;"), moved});
  EXPECT_EQ(n[0], n[1]);
}

// Branch, switch and catch targets are ordinals over the rendered
// instructions: a position between instructions changes no ordinal, a target
// that moves changes the body.
TEST_F(StableClassKeyTest, targets_are_ordinals_over_rendered_instructions) {
  auto with_code = [](const std::string& name, const std::string& code) {
    ClassSpec s;
    s.name = name;
    s.interfaces = {"Ljava/lang/Runnable;"};
    s.methods = {R"((method (public) ")" + name + R"(.run:()V" ()" + code +
                 "))"};
    return s;
  };
  auto pos = [](const std::string& name) {
    return R"((.pos:dbg_0 ")" + name + R"(.run:()V" "Outer.java" 7))";
  };
  const std::string head =
      R"((load-param-object v0) (sget "LOuter;.flag:I") (move-result-pseudo v1))";
  const std::string a = R"((invoke-static () "Lcom/a/Log;.a:()V"))";
  const std::string b = R"((invoke-static () "Lcom/a/Log;.b:()V"))";
  auto branch = [&](const std::string& name, bool moved, bool with_pos) {
    return with_code(name,
                     head + " (if-eqz v1 :skip) " + (moved ? "(:skip) " : "") +
                         a + " " + (with_pos ? pos(name) : "") +
                         (moved ? "" : " (:skip) ") + b + " (return-void)");
  };
  auto br = names({branch("LOuter$1;", false, false),
                   branch("LOuter$2;", false, true),
                   branch("LOuter$3;", true, false)});
  EXPECT_EQ(br[0], br[1]);
  EXPECT_NE(br[0].body, br[2].body);
  // `move-result-pseudo` merges into `sget` and takes no ordinal: the target
  // is the fourth rendered instruction, `b`, at ordinal 3.
  EXPECT_NE(
      rendering(branch("LOuter$10;", false, false)).find("IF_EQZ v1 @3\n"),
      std::string::npos);

  auto switching = [&](const std::string& name, bool swapped, bool with_pos) {
    return with_code(name, head + " (switch v1 (:x :y)) (return-void) (:x " +
                               (swapped ? "1" : "0") + ") " +
                               (with_pos ? pos(name) : "") + a +
                               " (return-void) (:y " + (swapped ? "0" : "1") +
                               ") " + b + " (return-void)");
  };
  auto sw = names({switching("LOuter$4;", false, false),
                   switching("LOuter$5;", false, true),
                   switching("LOuter$6;", true, false)});
  EXPECT_EQ(sw[0], sw[1]);
  EXPECT_NE(sw[0].body, sw[2].body);
  EXPECT_NE(rendering(switching("LOuter$11;", false, false))
                .find("SWITCH v1 [0:3,1:5,]\n"),
            std::string::npos);

  auto guarded = [&](const std::string& name, bool wider, bool with_pos) {
    return with_code(name, head + " (.try_start t) " + a + " " +
                               (wider ? "" : "(.try_end t) ") +
                               (with_pos ? pos(name) : "") + b + " " +
                               (wider ? "(.try_end t) " : "") +
                               "(return-void) (.catch (t)) (move-exception v2) "
                               "(throw v2)");
  };
  auto tr = names({guarded("LOuter$7;", false, false),
                   guarded("LOuter$8;", false, true),
                   guarded("LOuter$9;", true, false)});
  EXPECT_EQ(tr[0], tr[1]);
  EXPECT_NE(tr[0].body, tr[2].body);
  EXPECT_NE(
      rendering(guarded("LOuter$12;", false, false)).find("try 1 2 [*:4,]\n"),
      std::string::npos);

  // The same instructions, with the two regions' handlers swapped: only the
  // catch targets differ.
  auto two_handlers = [&](const std::string& name, bool swapped) {
    auto first = swapped ? std::string("u") : std::string("t");
    auto second = swapped ? std::string("t") : std::string("u");
    return with_code(name, head + " (.try_start " + first + ") " + a +
                               " (.try_end " + first + ") (.try_start " +
                               second + ") " + b + " (.try_end " + second +
                               ") (return-void) (.catch (t)) (move-exception "
                               "v2) (throw v2) (.catch (u)) (move-exception "
                               "v2) (throw v2)");
  };
  auto hd = names(
      {two_handlers("LOuter$13;", false), two_handlers("LOuter$14;", true)});
  EXPECT_NE(hd[0].body, hd[1].body);
}

// Two lambda bodies renumbered: the class stores its methods by raw name, so
// they come in the other order; the rendering sorts them by their text.
TEST_F(StableClassKeyTest, renumbered_members_render_in_one_order) {
  auto with_bodies = [](const std::string& name, const std::string& first,
                        const std::string& second, int line) {
    auto body = [&](const std::string& method, const std::string& str) {
      return R"((method (private static) ")" + name + "." + method +
             R"(:()V" ((.pos:dbg_0 ")" + name + "." + method +
             R"(:()V" "Outer.java" )" + std::to_string(line) +
             R"() (const-string ")" + str +
             R"(") (move-result-pseudo-object v0) (invoke-static (v0) "Lcom/a/Log;.d:(Ljava/lang/String;)V") (return-void))))";
    };
    ClassSpec s;
    s.name = name;
    s.methods = {body("lambda$run$0", first), body("lambda$run$1", second)};
    return s;
  };
  auto n = names({with_bodies("LOuter$1;", "a", "b", 10),
                  with_bodies("LOuter$2;", "b", "a", 20)});
  EXPECT_EQ(n[0], n[1]);
}

TEST_F(StableClassKeyTest, body_edit_changes_body_host_sketch_not_site) {
  auto n = names({runnable("LOuter$1;", "done"), runnable("LOuter$2;", "x")});
  EXPECT_NE(n[0].body, n[1].body);
  EXPECT_NE(n[0].host, n[1].host);
  EXPECT_NE(n[0].sketch, n[1].sketch);
  EXPECT_EQ(n[0].site, n[1].site);
  EXPECT_EQ(n[0].kind, n[1].kind);
  // Only the string changed, so the sketches stay similar though body and host
  // differ.
  EXPECT_GE(n[0].similarity(n[1]), 0.5);
}

TEST_F(StableClassKeyTest, enclosing_rename_changes_body_and_site_not_host) {
  auto n = names({runnable("LOuter$1;", "done", "start"),
                  runnable("LOuter$2;", "done", "begin")});
  EXPECT_NE(n[0].body, n[1].body);
  EXPECT_NE(n[0].site, n[1].site);
  EXPECT_EQ(n[0].host, n[1].host);
  EXPECT_EQ(n[0].sketch, n[1].sketch);
}

TEST_F(StableClassKeyTest, package_move_of_a_referenced_class) {
  auto moved = runnable("LOuter$2;");
  for (auto& m : moved.methods) {
    auto pos = m.find("Lcom/a/Log;");
    if (pos != std::string::npos) {
      m.replace(pos, 11, "Lcom/b/Log;");
    }
  }
  auto n = names({runnable("LOuter$1;"), moved});
  EXPECT_EQ(n[0], n[1]);
}

TEST_F(StableClassKeyTest, kotlin_metadata_is_not_part_of_the_name) {
  auto a = runnable("LOuter$1;");
  a.metadata_mv = {1, 9, 0};
  auto b = runnable("LOuter$2;");
  b.metadata_mv = {2, 1, 0};
  auto n = names({a, b});
  EXPECT_EQ(n[0], n[1]);
}

TEST_F(StableClassKeyTest, kinds) {
  auto anonymous = runnable("LOuter$1;");
  auto local = runnable("LOuter$1Local;");
  local.inner_class = "Local";
  auto d8 = runnable("LOuter$$ExternalSyntheticLambda0;");
  d8.inner_class.reset();
  d8.enclosing_method.reset();
  d8.access = ACC_PUBLIC | ACC_FINAL | ACC_SYNTHETIC;
  auto synthetic = runnable("LOuter$2;");
  synthetic.inner_class.reset();
  synthetic.access = ACC_FINAL | ACC_SYNTHETIC;
  auto kotlin = runnable("LOuter$start$1;");
  kotlin.super = "Lkotlin/jvm/internal/Lambda;";
  kotlin.interfaces = {"Lkotlin/jvm/functions/Function0;"};
  auto suspend = runnable("LOuter$start$2;");
  suspend.super = "Lkotlin/coroutines/jvm/internal/SuspendLambda;";
  auto continuation = runnable("LOuter$start$3;");
  continuation.super = "Lkotlin/coroutines/jvm/internal/ContinuationImpl;";
  auto function = runnable("LOuter$start$4;");
  function.interfaces = {"Lkotlin/jvm/functions/FunctionN;"};
  auto suspend_function = runnable("LOuter$start$5;");
  suspend_function.interfaces = {"Lkotlin/jvm/functions/SuspendFunction1;"};
  auto n = names({anonymous, local, d8, synthetic, kotlin, suspend,
                  continuation, function, suspend_function});
  EXPECT_EQ(n[0].kind, Kind::ANONYMOUS);
  EXPECT_EQ(n[1].kind, Kind::OTHER);
  EXPECT_EQ(n[2].kind, Kind::D8_LAMBDA);
  EXPECT_EQ(n[2].prefix, "Outer$");
  EXPECT_EQ(n[3].kind, Kind::D8_LAMBDA);
  EXPECT_EQ(n[4].kind, Kind::KOTLIN);
  EXPECT_EQ(n[4].prefix, "Outer$start");
  EXPECT_EQ(n[5].kind, Kind::KOTLIN);
  EXPECT_EQ(n[6].kind, Kind::KOTLIN);
  EXPECT_EQ(n[7].kind, Kind::KOTLIN);
  EXPECT_EQ(n[8].kind, Kind::KOTLIN);
}

// The prefix comes from the name the input spells (the deobfuscated name),
// not from an obfuscated one.
TEST_F(StableClassKeyTest, prefix_of_the_deobfuscated_name) {
  auto* cls = make_class(runnable("Lcom/x/a;"));
  cls->set_deobfuscated_name("Lcom/x/Feed$1;");
  EXPECT_EQ(class_prefix(cls), "com/x/Feed");
  Scope scope{cls};
  auto name = compute(Renderer(scope), cls);
  ASSERT_TRUE(name);
  EXPECT_EQ(name->prefix, "com/x/Feed");
}

// Rendering numbers targets over the linear code: CFG code is refused.
TEST_F(StableClassKeyTest, cfg_code_is_refused) {
  Scope scope{make_class(runnable("LOuter$1;"))};
  for (auto* m : scope[0]->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  EXPECT_ANY_THROW(Renderer{scope});
  for (auto* m : scope[0]->get_all_methods()) {
    m->get_code()->clear_cfg();
  }
}

// A class without a behavioral method keeps its constructors, its field
// declarations and its own fields' names; `static-values` records whether some
// static value is nonzero.
TEST_F(StableClassKeyTest, class_without_behavior_keeps_its_plumbing) {
  ClassSpec plumbing;
  plumbing.name = "LOuter$1;";
  plumbing.fields = {{"LOuter$1;.value:I", ACC_PUBLIC | ACC_FINAL},
                     {"LOuter$1;.LIMIT:I", ACC_PUBLIC | ACC_STATIC}};
  plumbing.methods = {R"((method (public constructor) "LOuter$1;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LOuter$1;.value:I")
       (return-void))))"};
  auto* cls = make_class(plumbing);
  Scope scope{cls};
  auto text = Renderer(scope).render(cls).text;
  EXPECT_NE(text.find("method 65537 <init> ():void\n"), std::string::npos)
      << text;
  EXPECT_NE(text.find("field 17 value :int\n"), std::string::npos) << text;
  EXPECT_NE(text.find("IPUT v1 p0 f::SELF.value::int\n"), std::string::npos)
      << text;
  EXPECT_NE(text.find("static-values 0\n"), std::string::npos) << text;
  cls->get_sfields()[0]->set_value(int_value(3));
  text = Renderer(scope).render(cls).text;
  EXPECT_NE(text.find("static-values 1\n"), std::string::npos) << text;

  // With a behavioral method, an access to an own field still carries its
  // name and type.
  auto behavioral = runnable("LOuter$2;");
  behavioral.fields.emplace_back("LOuter$2;.value:I", ACC_PUBLIC | ACC_FINAL);
  behavioral.methods.emplace_back(R"((method (public) "LOuter$2;.get:()I"
      ((load-param-object v0)
       (iget v0 "LOuter$2;.value:I")
       (move-result-pseudo v1)
       (return v1))))");
  auto behavioral_text = rendering(behavioral);
  EXPECT_NE(behavioral_text.find("f::SELF.value::int"), std::string::npos)
      << behavioral_text;
}

// `EnclosingClass` is origin: it changes the body, not the host.
TEST_F(StableClassKeyTest, enclosing_class_is_origin) {
  auto enclosed = [](const std::string& name, const std::string& outer) {
    auto s = runnable(name);
    s.enclosing_method.reset();
    s.enclosing_class = outer;
    return s;
  };
  auto inner = enclosed("LOuter$1;", "LOuter;");
  auto other = enclosed("LOuter$2;", "LOther;");
  auto text = rendering(enclosed("LOuter$3;", "LOuter;"));
  EXPECT_NE(text.find("origin EnclosingClass {value=t:Outer;}\n"),
            std::string::npos)
      << text;
  auto n = names({inner, other});
  EXPECT_NE(n[0].body, n[1].body);
  EXPECT_EQ(n[0].host, n[1].host);
}

// D8 lambdas whose bodies differ only in which host lambda body they call:
// `lambda$f$N` is normalized, so without the callee's body digest they would
// share a name.
TEST_F(StableClassKeyTest, numbered_member_references_carry_the_body_digest) {
  ClassSpec host;
  host.name = "LHost;";
  host.methods = {
      R"((method (static) "LHost;.lambda$f$0:()V"
        ((const-string "zero") (move-result-pseudo-object v0)
         (invoke-static (v0) "Lcom/a/Log;.d:(Ljava/lang/String;)V")
         (return-void))))",
      R"((method (static) "LHost;.lambda$f$1:()V"
        ((const-string "one") (move-result-pseudo-object v0)
         (invoke-static (v0) "Lcom/a/Log;.d:(Ljava/lang/String;)V")
         (return-void))))"};
  Scope scope{make_class(d8_lambda("LHost$$ExternalSyntheticLambda0;",
                                   "LHost;.lambda$f$0")),
              make_class(d8_lambda("LHost$$ExternalSyntheticLambda1;",
                                   "LHost;.lambda$f$1")),
              make_class(host)};
  auto n = names_of(scope, 2);
  EXPECT_NE(n[0].body, n[1].body);
  EXPECT_EQ(n[0].site, n[1].site);
}

// The callee's digest spells the callee's own name normalized, so a lambda
// class whose callee was renumbered (`lambda$f$0` to `lambda$f$3`) keeps its
// whole name.
TEST_F(StableClassKeyTest, renumbered_callee_keeps_the_name) {
  ClassSpec host;
  host.name = "LHost;";
  for (const auto* callee : {"lambda$f$0", "lambda$f$3"}) {
    host.methods.push_back(R"((method (static) "LHost;.)" +
                           std::string(callee) + R"(:()V" ((return-void))))");
  }
  Scope scope{make_class(d8_lambda("LHost$$ExternalSyntheticLambda0;",
                                   "LHost;.lambda$f$0")),
              make_class(d8_lambda("LHost$$ExternalSyntheticLambda1;",
                                   "LHost;.lambda$f$3")),
              make_class(host)};
  auto n = names_of(scope, 2);
  EXPECT_EQ(n[0], n[1]);
}

// Adding a lambda to `Feed.bind` renumbers the `refresh` lambda class from
// `Feed$1` to `Feed$2`, and the instance body it calls through its captured
// `Feed` from `lambda$refresh$1$Feed` to `lambda$refresh$2$Feed`. The lambda
// class keeps its stable name. One `Feed` holds both bodies, since a test
// defines each class once.
TEST_F(StableClassKeyTest, feed_example_renumbered_instance_lambda_body) {
  ClassSpec feed;
  feed.name = "LFeed;";
  for (const auto* body : {"lambda$refresh$1$Feed", "lambda$refresh$2$Feed"}) {
    feed.methods.push_back(R"((method (public synthetic) "LFeed;.)" +
                           std::string(body) + R"(:()V"
        ((load-param-object v0)
         (const-string "refresh") (move-result-pseudo-object v1)
         (invoke-static (v1) "Lcom/a/Log;.d:(Ljava/lang/String;)V")
         (return-void))))");
  }
  // The D8 lambda class `name`, whose `run()` calls `body` on `f$0`.
  auto lambda = [](const std::string& name, const std::string& body) {
    auto field = name + ".f$0:LFeed;";
    ClassSpec s;
    s.name = name;
    s.access = ACC_PUBLIC | ACC_FINAL | ACC_SYNTHETIC;
    s.interfaces = {"Ljava/lang/Runnable;"};
    s.fields = {{field, ACC_PUBLIC | ACC_FINAL | ACC_SYNTHETIC}};
    s.methods = {R"((method (public constructor) ")" + name +
                     R"(.<init>:(LFeed;)V"
        ((load-param-object v0) (load-param-object v1)
         (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
         (iput-object v1 v0 ")" +
                     field + R"(")
         (return-void))))",
                 R"((method (public final) ")" + name + R"(.run:()V"
        ((load-param-object v0)
         (iget-object v0 ")" +
                     field + R"(")
         (move-result-pseudo-object v1)
         (invoke-virtual (v1) "LFeed;.)" +
                     body + R"(:()V")
         (return-void))))"};
    return s;
  };
  auto* feed_class = make_class(feed);
  Scope scope{make_class(lambda("LFeed$1;", "lambda$refresh$1$Feed")),
              make_class(lambda("LFeed$2;", "lambda$refresh$2$Feed")),
              feed_class};
  auto n = names_of(scope, 2);
  EXPECT_EQ(n[0], n[1]);
  auto text = Renderer(scope).render(scope[0]).text;
  EXPECT_NE(text.find("m:Feed.L:"), std::string::npos) << text;
}

// For `lambda -> A -> B`, a change to B's body changes the lambda's name. For
// `lambda -> A -> B -> C`, a change only in C's body does not: B's digest names
// C by its normalized name. These fixtures pin that boundary.
TEST_F(StableClassKeyTest, member_digests_are_two_levels_deep) {
  auto calling = [](const std::string& name, const std::string& member,
                    const std::string& callee) {
    ClassSpec s;
    s.name = name;
    s.methods = {R"((method (public static) ")" + name + "." + member +
                 R"(:()V" ((invoke-static () ")" + callee +
                 R"(:()V") (return-void))))"};
    return s;
  };
  auto logging = [](const std::string& name,
                    const std::vector<std::string>& members) {
    ClassSpec s;
    s.name = name;
    for (const auto& member : members) {
      s.methods.push_back(R"((method (public static) ")" + name + "." + member +
                          R"(:()V"
        ((const-string ")" +
                          member + R"(") (move-result-pseudo-object v0)
         (invoke-static (v0) "Lcom/a/Log;.d:(Ljava/lang/String;)V")
         (return-void))))");
    }
    return s;
  };
  Scope two{make_class(d8_lambda("La/Host$$ExternalSyntheticLambda0;",
                                 "La/Host;.lambda$f$0")),
            make_class(d8_lambda("La/Host$$ExternalSyntheticLambda1;",
                                 "Lb/Host;.lambda$f$0")),
            make_class(calling("La/Host;", "lambda$f$0", "LOther;.lambda$g$1")),
            make_class(calling("Lb/Host;", "lambda$f$0", "LOther;.lambda$g$2")),
            make_class(logging("LOther;", {"lambda$g$1", "lambda$g$2"}))};
  auto n = names_of(two, 2);
  EXPECT_NE(n[0], n[1]);
  // Digests (FNV-1a 64) computed outside Redex. Outer member
  // `La/Host;.lambda$f$0` (`docrfli3ilxge`) hashes:
  //   method 9 lambda$f$# ():void
  //     INVOKE_STATIC m:Other.L:mp7skgiubggko
  //     RETURN_VOID
  // Its callee `LOther;.lambda$g$1` (`mp7skgiubggko`) hashes:
  //   method 9 lambda$g$# ():void
  //     CONST_STRING s:10:lambda$g$1 >v0
  //     INVOKE_STATIC v0 m:Log.d
  //     RETURN_VOID
  auto text = Renderer(two).render(two[0]).text;
  EXPECT_NE(text.find("m:Host.L:docrfli3ilxge\n"), std::string::npos) << text;

  Scope three{
      make_class(d8_lambda("Lc/Host$$ExternalSyntheticLambda0;",
                           "Lc/Host;.lambda$f$0")),
      make_class(d8_lambda("Lc/Host$$ExternalSyntheticLambda1;",
                           "Ld/Host;.lambda$f$0")),
      make_class(calling("Lc/Host;", "lambda$f$0", "Lc/Mid;.lambda$m$0")),
      make_class(calling("Ld/Host;", "lambda$f$0", "Ld/Mid;.lambda$m$0")),
      make_class(calling("Lc/Mid;", "lambda$m$0", "LThird;.lambda$h$1")),
      make_class(calling("Ld/Mid;", "lambda$m$0", "LThird;.lambda$h$2")),
      make_class(logging("LThird;", {"lambda$h$1", "lambda$h$2"}))};
  auto m = names_of(three, 2);
  EXPECT_EQ(m[0].body, m[1].body);
}

// Reading `Host.left` rather than `Host.right` changes the method digest,
// even when the field name is the only difference.
TEST_F(StableClassKeyTest, digests_name_the_owners_fields) {
  ClassSpec host;
  host.name = "LHost;";
  host.fields = {{"LHost;.left:I", ACC_STATIC}, {"LHost;.right:I", ACC_STATIC}};
  for (const auto& [member, field] :
       std::vector<std::pair<std::string, std::string>>{
           {"lambda$f$0", "left"}, {"lambda$f$1", "right"}}) {
    host.methods.push_back(R"((method (static) "LHost;.)" + member +
                           R"(:()V" ((sget "LHost;.)" + field +
                           R"(:I") (move-result-pseudo v0) (return-void))))");
  }
  Scope scope{make_class(d8_lambda("LHost$$ExternalSyntheticLambda0;",
                                   "LHost;.lambda$f$0")),
              make_class(d8_lambda("LHost$$ExternalSyntheticLambda1;",
                                   "LHost;.lambda$f$1")),
              make_class(host)};
  auto n = names_of(scope, 2);
  EXPECT_NE(n[0], n[1]);
}

// `Child.access$000()` keeps `Child` in the rendering but uses the digest
// of the method declared by `Base`. An unresolved reference keeps its
// normalized method name.
TEST_F(StableClassKeyTest, digest_of_the_resolved_definition) {
  ClassSpec base;
  base.name = "LBase;";
  base.methods = {R"((method (static) "LBase;.access$000:()V"
        ((const-string "base") (move-result-pseudo-object v0)
         (invoke-static (v0) "Lcom/a/Log;.d:(Ljava/lang/String;)V")
         (return-void))))"};
  ClassSpec child;
  child.name = "LChild;";
  child.super = "LBase;";
  Scope scope{make_class(d8_lambda("LHost$$ExternalSyntheticLambda0;",
                                   "LChild;.access$000")),
              make_class(d8_lambda("LHost$$ExternalSyntheticLambda1;",
                                   "LBase;.access$000")),
              make_class(d8_lambda("LHost$$ExternalSyntheticLambda2;",
                                   "LMissing;.access$000")),
              make_class(base), make_class(child)};
  Renderer renderer(scope);
  auto inherited = renderer.render(scope[0]).text;
  auto declared = renderer.render(scope[1]).text;
  auto at = declared.find("m:Base.L:");
  ASSERT_NE(at, std::string::npos) << declared;
  auto digest = declared.substr(at + 9, BODY_WIDTH);
  EXPECT_NE(inherited.find("m:Child.L:" + digest + "\n"), std::string::npos)
      << inherited;
  auto missing = renderer.render(scope[2]).text;
  EXPECT_NE(missing.find("m:Missing.access$#\n"), std::string::npos) << missing;
}

// D8 calls a private `lambda$f$N` body through a `$r8$lambda$` bridge in the
// same class, and a bridge's digest carries its body's digest. The two bridges
// in `a` call different bodies, so their lambda classes differ. The first
// bridge in `b` calls the same body as the first in `a`, under another number,
// so their lambda classes share a body digest.
TEST_F(StableClassKeyTest, r8_lambda_bridges_carry_their_body_digest) {
  auto host = [](const std::string& name, const std::string& first,
                 const std::string& second) {
    ClassSpec s;
    s.name = name;
    for (const auto& [member, text] :
         std::vector<std::pair<std::string, std::string>>{{first, "one"},
                                                          {second, "two"}}) {
      s.methods.push_back(R"((method (private static) ")" + name + "." +
                          member + R"(:()V"
        ((const-string ")" +
                          text + R"(") (move-result-pseudo-object v0)
         (invoke-static (v0) "Lcom/a/Log;.d:(Ljava/lang/String;)V")
         (return-void))))");
    }
    for (const auto& [bridge, member] :
         std::vector<std::pair<std::string, std::string>>{
             {"$r8$lambda$Ab", first}, {"$r8$lambda$Cd", second}}) {
      s.methods.push_back(R"((method (public static synthetic) ")" + name +
                          "." + bridge + R"(:()V"
        ((invoke-static () ")" +
                          name + "." + member + R"(:()V") (return-void))))");
    }
    return s;
  };
  Scope scope{make_class(d8_lambda("La/Host$$ExternalSyntheticLambda0;",
                                   "La/Host;.$r8$lambda$Ab")),
              make_class(d8_lambda("La/Host$$ExternalSyntheticLambda1;",
                                   "La/Host;.$r8$lambda$Cd")),
              make_class(d8_lambda("Lb/Host$$ExternalSyntheticLambda0;",
                                   "Lb/Host;.$r8$lambda$Ab")),
              make_class(host("La/Host;", "lambda$f$0", "lambda$f$1")),
              make_class(host("Lb/Host;", "lambda$f$1", "lambda$f$0"))};
  auto n = names_of(scope, 3);
  EXPECT_NE(n[0], n[1]);
  EXPECT_EQ(n[0].body, n[2].body);
}

// A numbered member without code (`native`) has no digest and keeps its
// normalized name: callbacks calling `lambda$open$0` and `lambda$close$0`
// differ.
TEST_F(StableClassKeyTest, codeless_numbered_callees_keep_their_names) {
  ClassSpec natives;
  natives.name = "LNative;";
  Scope scope{make_class(d8_lambda("LHost$$ExternalSyntheticLambda0;",
                                   "LNative;.lambda$open$0")),
              make_class(d8_lambda("LHost$$ExternalSyntheticLambda1;",
                                   "LNative;.lambda$close$0")),
              make_class(natives)};
  for (const auto* name : {"lambda$open$0", "lambda$close$0"}) {
    auto* m = DexMethod::make_method(std::string("LNative;.") + name + ":()V")
                  ->make_concrete(ACC_STATIC | ACC_NATIVE, false);
    scope.back()->add_method(m);
  }
  auto n = names_of(scope, 2);
  EXPECT_NE(n[0], n[1]);
  auto text = Renderer(scope).render(scope[0]).text;
  EXPECT_NE(text.find("m:Native.lambda$open$#\n"), std::string::npos) << text;
}

// Builds a `$WhenMappings` class `name` in kotlinc's shape: its static
// initializer builds `$EnumSwitchMapping$<N>` for each (N, enum, constants) of
// `tables`, maps each constant to its position plus 1, and puts each store in a
// try block of its own.
ClassSpec when_mappings(
    const std::string& name,
    const std::vector<std::tuple<int, std::string, std::vector<std::string>>>&
        tables) {
  ClassSpec s;
  s.name = name;
  std::string code;
  for (const auto& [n, e, constants] : tables) {
    auto field = name + ".$EnumSwitchMapping$" + std::to_string(n) + ":[I";
    s.fields.emplace_back(field, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
    code += R"((invoke-static () ")" + e + ".values:()[" + e + R"(")
        (move-result-object v0) (array-length v0) (move-result-pseudo v0)
        (new-array v0 "[I") (move-result-pseudo-object v0))";
    for (size_t i = 0; i < constants.size(); ++i) {
      auto label = "c" + std::to_string(n) + "_" + std::to_string(i);
      code += "(.try_start " + label + ")";
      code += R"((sget-object ")" + e + "." + constants[i] + ":" + e + R"(")
          (move-result-pseudo-object v1)
          (invoke-virtual (v1) ")" +
              e + R"(.ordinal:()I") (move-result v1)
          (const v2 )" +
              std::to_string(i + 1) + R"() (aput v2 v0 v1))";
      code += "(.try_end " + label + ") (.catch (" + label +
              ") \"Ljava/lang/NoSuchFieldError;\")";
    }
    code += R"((sput-object v0 ")" + field + R"("))";
  }
  s.methods = {R"((method (static constructor) ")" + name +
               R"(.<clinit>:()V" ()" + code + "(return-void)))"};
  return s;
}

// kotlinc numbers the `$EnumSwitchMapping$N` fields of a `$WhenMappings` class
// in the order it compiles the `when`s over different enums that share that
// class. A class that reads such a field names it by its content (enum and case
// per constant), so the reading class keeps its stable name when another `when`
// renumbers the field, and gets another name when the content differs.
TEST_F(StableClassKeyTest, enum_switch_mappings_by_content) {
  auto reading = [](const std::string& name, const std::string& field) {
    auto s = runnable(name);
    s.methods.push_back(R"((method (public) ")" + name +
                        R"(.map:(LColor;)I" ((load-param-object v0)
         (load-param-object v1)
         (sget-object ")" +
                        field + R"(")
         (move-result-pseudo-object v2)
         (invoke-virtual (v1) "LColor;.ordinal:()I") (move-result v3)
         (aget v2 v3) (move-result-pseudo v4) (return v4))))");
    return s;
  };
  std::tuple<int, std::string, std::vector<std::string>> shape{
      0, "LShape;", {"ROUND"}};
  Scope scope{
      make_class(reading("La/Feed$1;",
                         "La/Feed$WhenMappings;.$EnumSwitchMapping$1:[I")),
      make_class(reading("Lb/Feed$1;",
                         "Lb/Feed$WhenMappings;.$EnumSwitchMapping$0:[I")),
      make_class(reading("Lc/Feed$1;",
                         "Lc/Feed$WhenMappings;.$EnumSwitchMapping$0:[I")),
      make_class(reading("Ld/Feed$1;",
                         "Ld/Feed$WhenMappings;.$EnumSwitchMapping$0:[I")),
      make_class(when_mappings("La/Feed$WhenMappings;",
                               {shape, {1, "LColor;", {"RED", "BLUE"}}})),
      make_class(when_mappings("Lb/Feed$WhenMappings;",
                               {{0, "LColor;", {"RED", "BLUE"}}})),
      make_class(when_mappings("Lc/Feed$WhenMappings;",
                               {{0, "LColor;", {"BLUE", "RED"}}}))};
  // `d`'s `$WhenMappings` has no static initializer: the field keeps its name.
  ClassSpec bare;
  bare.name = "Ld/Feed$WhenMappings;";
  bare.fields = {{"Ld/Feed$WhenMappings;.$EnumSwitchMapping$0:[I",
                  ACC_PUBLIC | ACC_STATIC | ACC_FINAL}};
  scope.push_back(make_class(bare));
  auto n = names_of(scope, 4);
  EXPECT_EQ(n[0].body, n[1].body);
  EXPECT_NE(n[1].body, n[2].body);
  auto text = Renderer(scope).render(scope[0]).text;
  EXPECT_NE(
      text.find(
          "f:Feed$WhenMappings.$EnumSwitchMapping$#{Color:BLUE=2,RED=1,}"),
      std::string::npos)
      << text;
  auto bare_text = Renderer(scope).render(scope[3]).text;
  EXPECT_NE(bare_text.find("f:Feed$WhenMappings.$EnumSwitchMapping$0 "),
            std::string::npos)
      << bare_text;
}

// The three handler placements D8 uses are read: falling into the next store,
// jumped over after the store, and after the `return`. Any other initializer
// keeps the field's name: a store under a condition, an array whose length is
// not the enum's, a constant stored twice (sorted cases would read alike in
// either order), one try block over two stores (a missing first constant skips
// the second), or a store no handler covers.
TEST_F(StableClassKeyTest, enum_switch_mappings_need_the_kotlinc_shape) {
  auto mappings = [](const std::string& name, const std::string& body,
                     const std::string& after_return = "") {
    ClassSpec s;
    s.name = name;
    s.fields = {{name + ".$EnumSwitchMapping$0:[I",
                 ACC_PUBLIC | ACC_STATIC | ACC_FINAL}};
    s.methods = {R"((method (static constructor) ")" + name +
                 R"(.<clinit>:()V" ()" + body + R"((sput-object v0 ")" + name +
                 R"(.$EnumSwitchMapping$0:[I") (return-void))" + after_return +
                 "))"};
    return s;
  };
  const std::string values = R"((invoke-static () "LColor;.values:()[LColor;")
      (move-result-object v0) (array-length v0) (move-result-pseudo v0)
      (new-array v0 "[I") (move-result-pseudo-object v0))";
  int labels = 0;
  // A store in a try block of its own whose handler falls into what follows.
  auto store = [&labels](const std::string& constant, int kase) {
    auto label = "s" + std::to_string(labels++);
    return "(.try_start " + label + ")" + R"((sget-object "LColor;.)" +
           constant + R"(:LColor;")
        (move-result-pseudo-object v1)
        (invoke-virtual (v1) "LColor;.ordinal:()I") (move-result v1)
        (const v2 )" +
           std::to_string(kase) + R"() (aput v2 v0 v1))" + "(.try_end " +
           label + ") (.catch (" + label +
           ") \"Ljava/lang/NoSuchFieldError;\")";
  };
  // As `store`, with the handler placed right after the store: the normal path
  // jumps over it, and the handler takes the exception and falls through.
  auto inline_handler = [&labels](const std::string& constant, int kase) {
    auto label = "s" + std::to_string(labels++);
    return "(.try_start " + label + ")" + R"((sget-object "LColor;.)" +
           constant + R"(:LColor;")
        (move-result-pseudo-object v1)
        (invoke-virtual (v1) "LColor;.ordinal:()I") (move-result v1)
        (const v2 )" +
           std::to_string(kase) + R"() (aput v2 v0 v1))" + "(.try_end " +
           label + ") (goto :n" + label + ") (.catch (" + label +
           ") \"Ljava/lang/NoSuchFieldError;\") (move-exception v3) (:n" +
           label + ")";
  };
  // One try block over two stores: a missing first constant skips the
  // second store too.
  auto shared_try = std::string("(.try_start t)") + R"(
        (sget-object "LColor;.RED:LColor;") (move-result-pseudo-object v1)
        (invoke-virtual (v1) "LColor;.ordinal:()I") (move-result v1)
        (const v2 1) (aput v2 v0 v1)
        (sget-object "LColor;.BLUE:LColor;") (move-result-pseudo-object v1)
        (invoke-virtual (v1) "LColor;.ordinal:()I") (move-result v1)
        (const v2 2) (aput v2 v0 v1)
        (.try_end t) (.catch (t) "Ljava/lang/NoSuchFieldError;"))";
  std::vector<ClassSpec> tables{
      mappings("La/Feed$WhenMappings;", values + store("RED", 1)),
      mappings("Lb/Feed$WhenMappings;",
               values +
                   R"((sget-boolean "LFlags;.on:Z") (move-result-pseudo v3)
                   (if-eqz v3 :skip))" +
                   store("RED", 1) + "(:skip)"),
      mappings("Lc/Feed$WhenMappings;",
               R"((const v0 1) (new-array v0 "[I")
                 (move-result-pseudo-object v0))" +
                   store("RED", 1)),
      mappings("Ld/Feed$WhenMappings;",
               values + store("RED", 1) + store("RED", 2)),
      mappings("Le/Feed$WhenMappings;",
               values + store("RED", 2) + store("RED", 1)),
      mappings("Lf/Feed$WhenMappings;", values + shared_try),
      mappings("Lg/Feed$WhenMappings;", values + inline_handler("RED", 1)),
      mappings("Li/Feed$WhenMappings;",
               values + R"((.try_start o)
        (sget-object "LColor;.RED:LColor;") (move-result-pseudo-object v1)
        (invoke-virtual (v1) "LColor;.ordinal:()I") (move-result v1)
        (const v2 1) (aput v2 v0 v1) (.try_end o) (:back))",
               R"((.catch (o) "Ljava/lang/NoSuchFieldError;")
        (move-exception v3) (goto :back))"),
      mappings("Lh/Feed$WhenMappings;",
               values + R"((sget-object "LColor;.RED:LColor;")
        (move-result-pseudo-object v1)
        (invoke-virtual (v1) "LColor;.ordinal:()I") (move-result v1)
        (const v2 1) (aput v2 v0 v1))")};
  for (const auto& t : tables) {
    auto reader = runnable(t.name.substr(0, t.name.find('$')) + "$1;");
    reader.methods.push_back(R"((method (public) ")" + reader.name +
                             R"(.map:()[I" ((load-param-object v0)
         (sget-object ")" + t.name +
                             R"(.$EnumSwitchMapping$0:[I")
         (move-result-pseudo-object v1) (return-object v1))))");
    Scope scope{make_class(reader), make_class(t)};
    auto text = Renderer(scope).render(scope[0]).text;
    bool by_content = t.name[1] == 'a' || t.name[1] == 'g' || t.name[1] == 'i';
    EXPECT_EQ(text.find("$EnumSwitchMapping$#{Color:RED=1,}") !=
                  std::string::npos,
              by_content)
        << text;
    EXPECT_EQ(text.find("$EnumSwitchMapping$0 ") != std::string::npos,
              !by_content)
        << text;
  }
}

// `(const v1 1) (aput v1 v0 v1)` overwrites RED's index and writes
// `a[1] = 1`. The renderer must keep the numbered field name rather than
// record that RED maps to case 1.
TEST_F(StableClassKeyTest, enum_switch_mappings_case_keeps_the_index) {
  auto rendering = [](const std::string& name, const std::string& kase) {
    ClassSpec table;
    table.name = name;
    table.fields = {{name + ".$EnumSwitchMapping$0:[I",
                     ACC_PUBLIC | ACC_STATIC | ACC_FINAL}};
    table.methods = {R"((method (static constructor) ")" + name +
                     R"(.<clinit>:()V" (
        (invoke-static () "LColor;.values:()[LColor;")
        (move-result-object v0) (array-length v0) (move-result-pseudo v0)
        (new-array v0 "[I") (move-result-pseudo-object v0)
        (.try_start s)
        (sget-object "LColor;.RED:LColor;") (move-result-pseudo-object v1)
        (invoke-virtual (v1) "LColor;.ordinal:()I") (move-result v1)
        (const )" + kase +
                     R"( 1) (aput )" + kase + R"( v0 v1)
        (.try_end s) (.catch (s) "Ljava/lang/NoSuchFieldError;")
        (sput-object v0 ")" +
                     name + R"(.$EnumSwitchMapping$0:[I") (return-void))))"};
    auto reader = runnable(name.substr(0, name.find('$')) + "$1;");
    reader.methods.push_back(R"((method (public) ")" + reader.name +
                             R"(.map:()[I" ((load-param-object v0)
         (sget-object ")" + name +
                             R"(.$EnumSwitchMapping$0:[I")
         (move-result-pseudo-object v1) (return-object v1))))");
    Scope scope{make_class(reader), make_class(table)};
    return Renderer(scope).render(scope[0]).text;
  };
  auto kotlinc = rendering("La/Feed$WhenMappings;", "v2");
  EXPECT_NE(kotlinc.find("$EnumSwitchMapping$#{Color:RED=1,}"),
            std::string::npos)
      << kotlinc;
  auto overwritten = rendering("Lb/Feed$WhenMappings;", "v1");
  EXPECT_EQ(overwritten.find("$EnumSwitchMapping$#{"), std::string::npos)
      << overwritten;
  EXPECT_NE(overwritten.find("$EnumSwitchMapping$0 "), std::string::npos)
      << overwritten;
}

// In an input obfuscated before Redex, the enum's `values()` can be `a()`.
// Without a map the table is not recognized and the field keeps its numbered
// name; once the map restores `values`, the table reads by its content.
TEST_F(StableClassKeyTest, enum_switch_mappings_obfuscated_values) {
  ClassSpec color;
  color.name = "Lp/c;";
  color.methods = {R"((method (public static) "Lp/c;.a:()[Lp/c;"
      ((const v0 0) (return-object v0))))"};
  auto* enum_class = make_class(color);
  enum_class->set_deobfuscated_name("Lp/Color;");
  auto table = [](const std::string& name) {
    ClassSpec s;
    s.name = name;
    s.fields = {{name + ".$EnumSwitchMapping$0:[I",
                 ACC_PUBLIC | ACC_STATIC | ACC_FINAL}};
    s.methods = {R"((method (static constructor) ")" + name +
                 R"(.<clinit>:()V" (
        (invoke-static () "Lp/c;.a:()[Lp/c;") (move-result-object v0)
        (array-length v0) (move-result-pseudo v0)
        (new-array v0 "[I") (move-result-pseudo-object v0)
        (.try_start s)
        (sget-object "Lp/c;.RED:Lp/c;") (move-result-pseudo-object v1)
        (invoke-virtual (v1) "Lp/c;.ordinal:()I") (move-result v1)
        (const v2 1) (aput v2 v0 v1)
        (.try_end s) (.catch (s) "Ljava/lang/NoSuchFieldError;")
        (sput-object v0 ")" +
                 name + R"(.$EnumSwitchMapping$0:[I") (return-void))))"};
    return s;
  };
  auto* when_mappings = make_class(table("Lp/Feed$WhenMappings;"));
  auto reader = runnable("Lp/Feed$1;");
  reader.methods.emplace_back(R"((method (public) "Lp/Feed$1;.map:()[I"
      ((load-param-object v0)
       (sget-object "Lp/Feed$WhenMappings;.$EnumSwitchMapping$0:[I")
       (move-result-pseudo-object v1) (return-object v1))))");
  auto* cls = make_class(reader);
  Scope scope{cls, when_mappings, enum_class};
  auto unmapped = Renderer(scope).render(cls).text;
  EXPECT_NE(unmapped.find("$EnumSwitchMapping$0 "), std::string::npos)
      << unmapped;
  DexMethod::get_method("Lp/c;.a:()[Lp/c;")
      ->as_def()
      ->set_deobfuscated_name("Lp/Color;.values:()[Lp/Color;");
  auto mapped = Renderer(scope).render(cls).text;
  EXPECT_NE(mapped.find("$EnumSwitchMapping$#{Color:RED=1,}"),
            std::string::npos)
      << mapped;
}

TEST_F(StableClassKeyTest, compute_all_names_only_numbered_classes) {
  Scope scope{make_class(runnable("LOuter$1;")),
              make_class(runnable("LOuter$Inner;"))};
  auto all = compute_all(scope);
  EXPECT_EQ(all.size(), 1u);
  ASSERT_NE(all.find(scope[0]), all.end());
  EXPECT_EQ(all.at(scope[0]), *compute(Renderer(scope), scope[0]));
}

// Method boundaries, the string length prefix and origin lines keep this
// fixture's rendering unambiguous.
TEST_F(StableClassKeyTest, rendering_separates_members) {
  auto text = rendering(runnable("LOuter$1;"));
  EXPECT_NE(text.find("method 1 run ():void\n"), std::string::npos) << text;
  // A string by its length, so that no string reads as other rendered items.
  EXPECT_NE(text.find("CONST_STRING s:4:done >v1"), std::string::npos) << text;
  EXPECT_NE(text.find("origin EnclosingMethod EM:Outer.start\n"),
            std::string::npos)
      << text;
  // A behavioral method exists: no constructor, no field declarations.
  EXPECT_EQ(text.find("<init>"), std::string::npos) << text;
  EXPECT_EQ(text.find("field "), std::string::npos) << text;
}

// A method's parameter types stay apart, and a primitive never reads as a
// class with a one-letter name.
TEST_F(StableClassKeyTest, prototypes_keep_their_types_apart) {
  auto with_signature = [](const std::string& name, const std::string& proto,
                           const std::string& loads) {
    auto s = runnable(name);
    s.methods.push_back(R"((method (public) ")" + name + ".use:" + proto +
                        R"(" ((load-param-object v0) )" + loads +
                        " (return-void)))");
    return s;
  };
  const std::string two = "(load-param-object v1) (load-param-object v2)";
  auto n = names(
      {with_signature("LOuter$1;", "(LAB;LC;)V", two),
       with_signature("LOuter$2;", "(LA;LBC;)V", two),
       with_signature("LOuter$3;", "(I)V", "(load-param v1)"),
       with_signature("LOuter$4;", "(LI;)V", "(load-param-object v1)"),
       // kotlinc can name a class `int`.
       with_signature("LOuter$5;", "(Lp/int;)V", "(load-param-object v1)")});
  EXPECT_NE(n[0].body, n[1].body);
  EXPECT_NE(n[2].body, n[3].body);
  EXPECT_NE(n[2].body, n[4].body);
}

// The class's own type renders as `:SELF`; a real class `p.SELF` renders
// differently, so two local classes `Local`, one returning its own class and
// one `p.SELF.class`, get two names.
TEST_F(StableClassKeyTest, own_type_and_a_class_named_self_render_apart) {
  auto returning_class = [](const std::string& name,
                            const std::string& literal) {
    auto s = runnable(name);
    s.methods.push_back(R"((method (public) ")" + name +
                        R"(.type:()Ljava/lang/Class;" ((load-param-object v0)
         (const-class ")" +
                        literal +
                        R"(") (move-result-pseudo-object v1)
         (return-object v1))))");
    s.inner_class = "Local";
    return s;
  };
  auto n = names({returning_class("Lp/Host$1Local;", "Lp/Host$1Local;"),
                  returning_class("Lp/Host$2Local;", "Lp/SELF;")});
  EXPECT_EQ(n[0].prefix, n[1].prefix);
  EXPECT_NE(n[0], n[1]);
}

// `invoke-polymorphic` renders its method and its call site's prototype.
TEST_F(StableClassKeyTest, invoke_polymorphic_renders_target_and_prototype) {
  auto calling = [](const std::string& name, const std::string& method,
                    const std::string& proto) {
    auto s = runnable(name);
    s.methods.push_back(
        R"((method (public) ")" + name +
        R"(.call:(Ljava/lang/invoke/MethodHandle;)V" ((load-param-object v0) (load-param-object v1) (invoke-polymorphic (v1) "Ljava/lang/invoke/MethodHandle;.)" +
        method + R"(:([Ljava/lang/Object;)Ljava/lang/Object;" ")" + proto +
        R"(") (return-void))))");
    return s;
  };
  auto n = names({calling("LOuter$1;", "invoke", "()V"),
                  calling("LOuter$2;", "invokeExact", "()V"),
                  calling("LOuter$3;", "invoke", "()I")});
  EXPECT_NE(n[0].body, n[1].body);
  EXPECT_NE(n[0].body, n[2].body);
}

// An array of the class's own type is `[:SELF`, apart from a sibling's array.
TEST_F(StableClassKeyTest, arrays_render_their_element_type) {
  auto returning = [](const std::string& name, const std::string& type) {
    auto s = runnable(name);
    s.methods.push_back(
        R"((method (public) ")" + name + ".all:()" + type +
        R"(" ((load-param-object v0) (const v1 0) (return-object v1))))");
    return s;
  };
  auto text = rendering(returning("LOuter$5;", "[LOuter$5;"));
  EXPECT_NE(text.find("()[:SELF"), std::string::npos) << text;
  auto n = names({returning("LOuter$1;", "[LOuter$1;"),
                  returning("LOuter$2;", "[LOuter$1;")});
  EXPECT_NE(n[0].body, n[1].body);
}

// A class `name` (deobfuscated to `deobfuscated`) with static `()V` methods,
// given as dex-name and deobfuscated-name pairs (empty: no map entry).
DexClass* mapped_class(
    const std::string& name,
    const std::string& deobfuscated,
    const std::vector<std::pair<std::string, std::string>>& methods) {
  ClassSpec s;
  s.name = name;
  for (const auto& [m, _] : methods) {
    s.methods.push_back(R"((method (public static) ")" + name + "." + m +
                        R"(:()V" ((return-void))))");
  }
  auto* cls = make_class(s);
  cls->set_deobfuscated_name(deobfuscated);
  for (const auto& [m, mapped] : methods) {
    if (!mapped.empty()) {
      DexMethod::get_method(name + "." + m + ":()V")
          ->as_def()
          ->set_deobfuscated_name(deobfuscated + "." + mapped + ":()V");
    }
  }
  return cls;
}

// D8's `lambda$f$N$<owner>` names the owner as it was spelled when D8 ran:
// the obfuscated name (`a`) when D8 ran after obfuscation, the source name
// (`p-Host`) when the map names the method. Either way, renumbering keeps the
// name of the lambda class that calls it. Each build is a host class and a
// lambda class, all named alike by the map.
TEST_F(StableClassKeyTest, d8_owner_suffix_of_an_obfuscated_owner) {
  Scope scope;
  auto build = [&](const std::string& host, const std::string& method,
                   const std::string& mapped) {
    scope.push_back(mapped_class(host, "Lp/Host;", {{method, mapped}}));
    auto* lambda =
        make_class(d8_lambda("L" + host.substr(1, host.size() - 2) + "Lambda;",
                             host + "." + method));
    lambda->set_deobfuscated_name("Lp/Host$$ExternalSyntheticLambda0;");
    scope.insert(scope.begin(), lambda);
  };
  // After obfuscation: the map does not name the method.
  build("La;", "lambda$f$0$a", "");
  build("Lb;", "lambda$f$1$b", "");
  // Before obfuscation: the map names it.
  build("Lc;", "c", "lambda$f$0$p-Host");
  build("Ld;", "d", "lambda$f$1$p-Host");
  auto n = names_of(scope, 4);
  EXPECT_EQ(n[0], n[1]);
  EXPECT_EQ(n[0], n[2]);
  EXPECT_EQ(n[0], n[3]);
}

// Strip an owner suffix only if what is left is numbered: D8 before obfuscation
// names the lambda body of `p/Host$a` (`a` in the dex) `lambda$f$N$p-Host$a`,
// so `$p-Host$a` comes off, not just `$a`. Renumbering keeps the name.
TEST_F(StableClassKeyTest, d8_owner_suffix_of_an_inner_class_named_alike) {
  Scope scope;
  for (const auto* n : {"0", "1"}) {
    auto host = std::string("L") + (n[0] == '0' ? "a" : "b") + ";";
    scope.push_back(
        mapped_class(host, "Lp/Host$a;",
                     {{"c", std::string("lambda$f$") + n + "$p-Host$a"}}));
    auto* lambda = make_class(d8_lambda(
        "L" + host.substr(1, host.size() - 2) + "Lambda;", host + ".c"));
    lambda->set_deobfuscated_name("Lp/Host$a$$ExternalSyntheticLambda0;");
    scope.insert(scope.begin(), lambda);
  }
  auto n = names_of(scope, 2);
  EXPECT_EQ(n[0], n[1]);
  auto text = Renderer(scope).render(scope[0]).text;
  EXPECT_NE(text.find("m:Host$a.L:"), std::string::npos) << text;
}

// The longer owner spelling wins when both leave a numbered name: for
// `p/Host$1$a`, `a` in the dex, `lambda$f$N$p-Host$1$a` without just `$a`
// would read as numbered by the `1` of `Host$1`.
TEST_F(StableClassKeyTest, d8_owner_suffix_longest_spelling) {
  Scope scope;
  for (const auto* n : {"0", "1"}) {
    auto host = std::string("L") + (n[0] == '0' ? "a" : "b") + ";";
    scope.push_back(
        mapped_class(host, "Lp/Host$1$a;",
                     {{"c", std::string("lambda$f$") + n + "$p-Host$1$a"}}));
    auto* lambda = make_class(d8_lambda(
        "L" + host.substr(1, host.size() - 2) + "Lambda;", host + ".c"));
    lambda->set_deobfuscated_name("Lp/Host$1$a$$ExternalSyntheticLambda0;");
    scope.insert(scope.begin(), lambda);
  }
  auto n = names_of(scope, 2);
  EXPECT_EQ(n[0], n[1]);
  auto text = Renderer(scope).render(scope[0]).text;
  EXPECT_NE(text.find(".L:"), std::string::npos) << text;
}

// A parameter's register renders by the parameter it holds. In a three-register
// frame `return v2` returns `y` of `apply(x, y)`; in a four-register frame the
// same text returns `x`, so the names must differ. Returning `y` in four- and
// five-register frames must render the same.
TEST_F(StableClassKeyTest, parameters_render_by_position) {
  auto callback = [](const std::string& name, int frame, int returned) {
    auto spec = runnable(name);
    auto self = std::to_string(frame - 3);
    auto x = std::to_string(frame - 2);
    auto y = std::to_string(frame - 1);
    spec.methods.push_back(R"((method (public) ")" + name +
                           R"(.apply:(II)I" ((load-param-object v)" + self +
                           ") (load-param v" + x + ") (load-param v" + y +
                           R"() (const v0 7)
         (invoke-static (v0) "Lcom/a/Log;.i:(I)V")
         (return v)" + std::to_string(returned) +
                           ")))");
    return spec;
  };
  auto n = names({callback("LOuter$1;", 3, 2), callback("LOuter$2;", 4, 2),
                  callback("LOuter$3;", 4, 3), callback("LOuter$4;", 5, 4)});
  EXPECT_NE(n[0], n[1]);
  EXPECT_NE(n[1], n[2]);
  EXPECT_EQ(n[2].body, n[3].body);
}

// A conditional branch over a jump that nothing else targets reads as the
// inverted branch to the jump's target: D8 writes that pair for a branch out
// of 16-bit range. A jump another branch targets stays.
TEST_F(StableClassKeyTest, branch_over_jump_reads_as_inverted_branch) {
  auto method = [](const std::string& name, const std::string& branch) {
    auto spec = runnable(name);
    spec.methods.push_back(R"((method (public) ")" + name +
                           R"(.check:(I)I" ((load-param-object v0)
         (load-param v1) )" +
                           branch +
                           R"( (const v2 1) (return v2)
         (:far) (const v2 2) (return v2))))");
    return spec;
  };
  auto n = names(
      {method("LOuter$1;", "(if-eqz v1 :far)"),
       method("LOuter$2;", "(if-nez v1 :near) (goto :far) (:near)"),
       method(
           "LOuter$3;",
           "(if-nez v1 :near) (:back) (goto :far) (:near) (if-ltz v1 :back)"),
       method("LOuter$4;", "(if-nez v1 :far)")});
  EXPECT_EQ(n[0], n[1]);
  EXPECT_NE(n[0], n[2]);
  EXPECT_NE(n[0], n[3]);
  // The jump the backward branch targets stays a jump.
  auto targeted = rendering(method(
      "LOuter$5;",
      "(if-nez v1 :near) (:back) (goto :far) (:near) (if-ltz v1 :back)"));
  EXPECT_NE(targeted.find("IF_NEZ p1 @2"), std::string::npos) << targeted;
  EXPECT_NE(targeted.find("GOTO @5"), std::string::npos) << targeted;
  EXPECT_NE(targeted.find("IF_LTZ p1 @1"), std::string::npos) << targeted;
}

// A `$default` helper belongs to the declaration whose prototype it forwards:
// in module `core`, `internal fun f(i: Int = 0)` compiles to the instance
// method `f$core(I)`, and a local `fun core(s: String = "")` inside `f()`
// compiles to the static `f$core(String)`. A call of the local function's
// helper keeps its module-like suffix, whatever the module's name; a call of
// the member's helper reads alike under either module name.
TEST_F(StableClassKeyTest, default_helper_by_its_declaration) {
  int n = 0;
  // Renders a class that calls the `$default` helper of `Host<n>.f$<module>`:
  // the member's when `member` is true, else the local function's; each call
  // gets a fresh scope.
  auto rendered = [&n](const std::string& module, bool member) {
    ++n;
    auto host = "LHost" + std::to_string(n) + ";";
    auto f = host + ".f$" + module;
    ClassSpec spec;
    spec.name = host;
    spec.methods.push_back(R"((method (public) ")" + f +
                           R"(:(I)V" ((load-param-object v0) (load-param v1)
         (return-void))))");
    spec.methods.push_back(R"((method (public static) ")" + f +
                           R"(:(Ljava/lang/String;)V" ((load-param-object v0)
         (return-void))))");
    auto member_helper = f + "$default:(" + host + "IILjava/lang/Object;)V";
    auto local_helper = f + "$default:(Ljava/lang/String;ILjava/lang/Object;)V";
    for (const auto& helper : {member_helper, local_helper}) {
      spec.methods.push_back(R"((method (public static) ")" + helper +
                             R"(" ((return-void))))");
    }
    auto caller = runnable("LOuter$" + std::to_string(n) + ";");
    caller.methods.push_back(R"((method (public) ")" + caller.name +
                             R"(.run:()V" ((load-param-object v0)
         (invoke-static () ")" +
                             (member ? member_helper : local_helper) +
                             R"(") (return-void))))");
    Scope scope{make_class(caller), make_class(spec)};
    return Renderer(scope).render(scope[0]).text;
  };
  for (const std::string module : {"core", "ui_core"}) {
    auto local = rendered(module, false);
    EXPECT_NE(local.find("f$" + module + "$default"), std::string::npos)
        << local;
    auto member = rendered(module, true);
    EXPECT_NE(member.find("f$MOD$default"), std::string::npos) << member;
  }
}

// kotlinc names a lambda of a multifile class part `f$lambda$N$<part>`,
// `<part>` the class's simple name: the lambda's number does not affect the
// stable name.
TEST_F(StableClassKeyTest, kotlin_file_part_lambda_suffix) {
  auto calling = [](const std::string& name, const std::string& callee) {
    auto spec = runnable(name);
    spec.methods.push_back(R"((method (public) ")" + name +
                           R"(.run:()V" ((load-param-object v0)
         (invoke-static () ")" +
                           callee + R"(")
         (return-void))))");
    return spec;
  };
  auto n = names(
      {calling("LOuter$1;", "Lp/NavKt__NavKt;.Nav$lambda$22$NavKt__NavKt:()V"),
       calling("LOuter$2;", "Lp/NavKt__NavKt;.Nav$lambda$23$NavKt__NavKt:()V"),
       calling("LOuter$3;", "Lp/NavKt__NavKt;.Nav$lambda$22$Other:()V"),
       calling("LOuter$4;", "Lp/NavKt__NavKt;.Nav$lambda$23$Other:()V")});
  EXPECT_EQ(n[0], n[1]);
  EXPECT_NE(n[2], n[3]);
}

// kotlinc names an `internal` instance member `<name>$<module>`, and a local
// function lifted out of `f` the static `f$<local>`: calls to the two lifted
// functions stay apart, while the module suffix of an instance method does not
// reach the name.
TEST_F(StableClassKeyTest, module_suffix_only_of_instance_methods) {
  auto calling = [](const std::string& name,
                    const std::string& callee,
                    const std::string& invoke) {
    auto spec = runnable(name);
    spec.methods.push_back(R"((method (public) ")" + name +
                           R"(.run:()V" ((load-param-object v0)
         ()" + invoke + R"( (v0) ")" +
                           callee + R"(")
         (return-void))))");
    return spec;
  };
  auto n =
      names({calling("LOuter$1;", "LOuter;.fling_Q1$toOffset:(LOuter$1;)V",
                     "invoke-static"),
             calling("LOuter$2;", "LOuter;.fling_Q1$toVelocity:(LOuter$2;)V",
                     "invoke-static"),
             calling("LOuter$3;", "LOuter$3;.getItems$feed_release:()V",
                     "invoke-virtual"),
             calling("LOuter$4;", "LOuter$4;.getItems$feed_debug:()V",
                     "invoke-virtual")});
  EXPECT_NE(n[0], n[1]);
  EXPECT_EQ(n[2], n[3]);
}

// In an input obfuscated before Redex, member names are the map's: a callback
// calling `Hooks.open()` keeps its name when the obfuscated names of `open`
// and `close` swap between builds, and differs from one calling `close()`.
TEST_F(StableClassKeyTest, members_by_their_deobfuscated_names) {
  Scope scope;
  auto callback = [&](const std::string& name, const std::string& target) {
    auto* cls = make_class(d8_lambda(name, target));
    cls->set_deobfuscated_name("Lp/Feed$$ExternalSyntheticLambda0;");
    scope.push_back(cls);
  };
  callback("Lb1/c;", "Lb1/a;.a");
  callback("Lb2/c;", "Lb2/a;.b");
  callback("Lb1/d;", "Lb1/a;.b");
  scope.push_back(
      mapped_class("Lb1/a;", "Lp/Hooks;", {{"a", "open"}, {"b", "close"}}));
  scope.push_back(
      mapped_class("Lb2/a;", "Lp/Hooks;", {{"a", "close"}, {"b", "open"}}));
  auto n = names_of(scope, 3);
  EXPECT_EQ(n[0], n[1]);
  EXPECT_NE(n[0], n[2]);
}

// The reference names `Child`, but `Base` declares `a`, which the map calls
// `open`: the call renders as `Child.open`.
TEST_F(StableClassKeyTest, inherited_member_by_its_deobfuscated_name) {
  ClassSpec child;
  child.name = "Lb3/k;";
  child.super = "Lb3/a;";
  auto* base = mapped_class("Lb3/a;", "Lp/Base;", {{"a", "open"}});
  auto* sub = make_class(child);
  sub->set_deobfuscated_name("Lp/Child;");
  auto* cls = make_class(d8_lambda("Lb3/c;", "Lb3/k;.a"));
  cls->set_deobfuscated_name("Lp/Feed$$ExternalSyntheticLambda0;");
  Scope scope{cls, base, sub};
  auto text = Renderer(scope).render(cls).text;
  EXPECT_NE(text.find("m:Child.open\n"), std::string::npos) << text;
}

// `EnclosingMethod` names a declaration: if `Host` does not declare `a`, the
// reference keeps `a`; it does not take `open` from `Base.a`.
TEST_F(StableClassKeyTest, enclosing_method_is_a_declaration) {
  ClassSpec host;
  host.name = "Lb4/h;";
  host.super = "Lb4/b;";
  auto* base = mapped_class("Lb4/b;", "Lp/Base;", {{"a", "open"}});
  auto* hosting = make_class(host);
  hosting->set_deobfuscated_name("Lp/Host;");
  auto spec = runnable("Lb4/x;");
  spec.enclosing_method = "Lb4/h;.a:()V";
  auto* inner = make_class(spec);
  inner->set_deobfuscated_name("Lp/Host$1;");
  Scope scope{inner, base, hosting};
  EXPECT_EQ(Renderer(scope).render(inner).enclosing_name, "a");
}

// An access to a field of the class itself names the field: D8 lambdas
// returning `f$0 - f$1` and `f$1 - f$0` of their captures are two names.
TEST_F(StableClassKeyTest, own_fields_are_named) {
  auto subtracting = [](const std::string& name, const std::string& first,
                        const std::string& second) {
    ClassSpec s;
    s.name = name;
    s.access = ACC_PUBLIC | ACC_FINAL | ACC_SYNTHETIC;
    s.interfaces = {"Ljava/util/function/IntSupplier;"};
    s.fields = {{name + ".f$0:I", ACC_PRIVATE | ACC_FINAL},
                {name + ".f$1:I", ACC_PRIVATE | ACC_FINAL}};
    s.methods = {R"((method (public) ")" + name + R"(.getAsInt:()I"
        ((load-param-object v0)
         (iget v0 ")" +
                 name + "." + first + R"(:I")
         (move-result-pseudo v1)
         (iget v0 ")" +
                 name + "." + second + R"(:I")
         (move-result-pseudo v2)
         (sub-int v3 v1 v2)
         (return v3))))"};
    return s;
  };
  auto n =
      names({subtracting("Lp/Host$$ExternalSyntheticLambda0;", "f$0", "f$1"),
             subtracting("Lp/Host$$ExternalSyntheticLambda1;", "f$1", "f$0")});
  EXPECT_EQ(n[0].prefix, n[1].prefix);
  EXPECT_NE(n[0], n[1]);
}

// A reference to a numbered synthetic member renders as its owner, one `L:`
// (never `L:L:`), and the member's body digest.
TEST_F(StableClassKeyTest, numbered_member_reference_text) {
  ClassSpec host;
  host.name = "LHost;";
  host.methods = {R"((method (static) "LHost;.lambda$f$0:()V"
        ((return-void))))"};
  Scope scope{make_class(d8_lambda("LHost$$ExternalSyntheticLambda0;",
                                   "LHost;.lambda$f$0")),
              make_class(host)};
  auto text = Renderer(scope).render(scope[0]).text;
  auto at = text.find("m:Host.L:");
  ASSERT_NE(at, std::string::npos) << text;
  EXPECT_EQ(text.find("L:L:"), std::string::npos) << text;
  auto digest = text.substr(at + 9, BODY_WIDTH + 1);
  EXPECT_EQ(digest.back(), '\n') << text;
}

// D8's `lambda$f$N$<owner>` body, renumbered: the owner suffix is stripped and
// the number normalized, so the lambda class keeps its whole name; a callee
// with other code gives another name.
TEST_F(StableClassKeyTest, renumbered_d8_lambda_body_with_owner_suffix) {
  ClassSpec host;
  host.name = "La/Host$Inner;";
  for (const auto* callee :
       {"lambda$f$0$a-Host$Inner", "lambda$f$3$a-Host$Inner"}) {
    host.methods.push_back(R"((method (static) "La/Host$Inner;.)" +
                           std::string(callee) + R"(:()V" ((return-void))))");
  }
  host.methods.emplace_back(
      R"((method (static) "La/Host$Inner;.lambda$f$5$a-Host$Inner:()V"
        ((const-string "five") (move-result-pseudo-object v0)
         (invoke-static (v0) "Lcom/a/Log;.d:(Ljava/lang/String;)V")
         (return-void))))");
  Scope scope{make_class(d8_lambda("La/Host$Inner$$ExternalSyntheticLambda0;",
                                   "La/Host$Inner;.lambda$f$0$a-Host$Inner")),
              make_class(d8_lambda("La/Host$Inner$$ExternalSyntheticLambda1;",
                                   "La/Host$Inner;.lambda$f$3$a-Host$Inner")),
              make_class(d8_lambda("La/Host$Inner$$ExternalSyntheticLambda2;",
                                   "La/Host$Inner;.lambda$f$5$a-Host$Inner")),
              make_class(host)};
  auto n = names_of(scope, 3);
  EXPECT_EQ(n[0], n[1]);
  EXPECT_NE(n[0].body, n[2].body);
  auto rendered = Renderer(scope).render(scope[0]).text;
  EXPECT_NE(rendered.find("m:Host$Inner.L:"), std::string::npos) << rendered;
}

// A change to this expected name means list rows written under the old
// rendering rules may no longer match (StableClassKey.h).
TEST_F(StableClassKeyTest, golden) {
  auto n = names({runnable("Lcom/x/Feed$1;")})[0];
  EXPECT_EQ(
      n.str(),
      "com/x/Feed#nyfsfgau4ndprabsswbg7nv7ag3czcfnq6abrstsqt33qjc2klti6rnz6h"
      "pygi3jdmxzoquk3gxwtbqxnhvzk6");
}

// Sorted lines for numbered output classes: a renamed input class keeps its
// line, a Redex-created class gets `-`, and a removed class or a name two
// output classes share gets none, in either order.
TEST_F(StableClassKeyTest, key_file_lines_name_numbered_output_classes) {
  auto* a = make_class(runnable("LKeys$1;"));
  auto* obfuscated = make_class(runnable("Lp/b;", "other"));
  obfuscated->set_deobfuscated_name("LKeys$2;");
  auto* plain = make_class(runnable("LKeys;"));
  auto* shared1 = make_class(runnable("LKeys$3;", "third"));
  auto* shared2 = make_class(runnable("Lp/a;", "fourth"));
  shared2->set_deobfuscated_name("LKeys$3;");
  auto* gone = make_class(runnable("LKeys$4;", "gone"));
  Scope input{a, obfuscated, plain, shared1, shared2, gone};
  auto names = compute_all(input);
  ASSERT_EQ(names.size(), 5u);
  const auto* renamed = DexString::make_string("LX/r;");
  g_redex->set_type_name(a->get_type(), renamed);
  UnorderedSet<const DexClass*> input_classes(input.begin(), input.end());
  auto* created = make_class(runnable("LKeys$9;"));
  const std::vector<std::pair<std::string, std::string>> expected{
      {"LKeys$1;", names.at(a).descriptor()},
      {"LKeys$2;", names.at(obfuscated).descriptor()},
      {"LKeys$9;", "-"}};
  Scope output{created, obfuscated, plain, shared2, a, shared1};
  EXPECT_EQ(key_file_lines(output, names, input_classes), expected);
  Scope reversed(output.rbegin(), output.rend());
  EXPECT_EQ(key_file_lines(reversed, names, input_classes), expected);
}

// In memory, the prefix and the line keep U+10400 as modified UTF-8's six bytes
// (two 3-byte surrogates); `write_key_file` writes UTF-8's four.
TEST_F(StableClassKeyTest, key_file_lines_keep_modified_utf8) {
  const std::string deseret = "\xed\xa0\x81\xed\xb0\x80";
  auto* cls = make_class(runnable("L" + deseret + "$1;"));
  Scope scope{cls};
  auto names = compute_all(scope);
  ASSERT_EQ(names.size(), 1u);
  EXPECT_EQ(names.at(cls).prefix, deseret);
  UnorderedSet<const DexClass*> input_classes{cls};
  EXPECT_EQ(key_file_lines(scope, names, input_classes),
            (std::vector<std::pair<std::string, std::string>>{
                {"L" + deseret + "$1;", names.at(cls).descriptor()}}));
  EXPECT_EQ(StableName::parse_descriptor(names.at(cls).descriptor()),
            names.at(cls));
}

// A ProGuard map can give the original name `p.Odd!$bind$1`, with a character
// dex forbids (a Kotlin class `Odd!` in backticks); the stable name on its line
// still parses back.
TEST_F(StableClassKeyTest, key_file_line_of_a_name_dex_forbids_parses_back) {
  auto* cls = make_class(runnable("Lv/a;"));
  cls->set_deobfuscated_name("Lp/Odd!$bind$1;");
  Scope scope{cls};
  auto names = compute_all(scope);
  ASSERT_EQ(names.size(), 1u);
  EXPECT_EQ(names.at(cls).prefix, "p/Odd!$bind");
  auto lines = key_file_lines(scope, names, {cls});
  ASSERT_EQ(lines.size(), 1u);
  EXPECT_EQ(lines[0].first, "Lp/Odd!$bind$1;");
  EXPECT_EQ(StableName::parse_descriptor(lines[0].second), names.at(cls));
}

// The key file is UTF-8, for the Python and Hive readers: a class named with
// U+10400 is written with the letter's 4 UTF-8 bytes in both columns, not the
// 6 bytes of modified UTF-8 Redex holds it in.
TEST_F(StableClassKeyTest, key_file_is_utf8) {
  const std::string mutf8 = "\xed\xa0\x81\xed\xb0\x80";
  const std::string utf8 = "\xf0\x90\x90\x80";
  auto* cls = make_class(runnable("L" + mutf8 + "$1;"));
  Scope scope{cls};
  auto names = compute_all(scope);
  ASSERT_EQ(names.size(), 1u);
  UnorderedSet<const DexClass*> input_classes(scope.begin(), scope.end());
  auto suffix = names.at(cls).str().substr(mutf8.size());
  std::ostringstream out;
  write_key_file(out, key_file_lines(scope, names, input_classes));
  EXPECT_EQ(out.str(), "L" + utf8 + "$1;\tL" + utf8 + suffix + ";\n");
}

// Lines are in the order of their UTF-8 bytes: U+FF21 (`EF BC A1` in both
// encodings) comes before U+10400 (`F0 ...` in UTF-8), though modified UTF-8
// (`ED ...`) orders them the other way.
TEST_F(StableClassKeyTest, key_file_is_sorted_as_utf8) {
  auto* bmp = make_class(runnable("L\xef\xbc\xa1$1;"));
  auto* supplementary = make_class(runnable("L\xed\xa0\x81\xed\xb0\x80$1;"));
  Scope scope{bmp, supplementary};
  UnorderedSet<const DexClass*> input_classes(scope.begin(), scope.end());
  std::ostringstream out;
  write_key_file(out, key_file_lines(scope, compute_all(scope), input_classes));
  auto text = out.str();
  auto first = text.find("L\xef\xbc\xa1$1;\t");
  auto second = text.find("L\xf0\x90\x90\x80$1;\t");
  ASSERT_NE(first, std::string::npos) << text;
  ASSERT_NE(second, std::string::npos) << text;
  EXPECT_LT(first, second) << text;
}

TEST_F(StableClassKeyTest, merges_name_input_classes) {
  auto* a = make_class(runnable("LOuter$1;"));
  auto* b = make_class(runnable("LOuter$2;"));
  auto* shape = make_class(runnable("LShape;"));
  auto* top = make_class(runnable("LTop;"));
  EXPECT_TRUE(merged_members(shape->get_type()).empty());
  EXPECT_EQ(merger_of(a), nullptr);

  record_merge(shape->get_type(), b);
  record_merge(shape->get_type(), a);
  EXPECT_EQ(merged_members(shape->get_type()),
            (std::vector<const DexClass*>{a, b}));
  EXPECT_EQ(merger_of(a), shape->get_type());

  // When `top` absorbs `shape`, it inherits both classes that `shape` absorbed.
  record_merge(top->get_type(), shape);
  EXPECT_TRUE(merged_members(shape->get_type()).empty());
  EXPECT_EQ(merged_members(top->get_type()),
            (std::vector<const DexClass*>{a, b, shape}));
  EXPECT_EQ(merger_of(a), top->get_type());
  EXPECT_EQ(merger_of(shape), top->get_type());
}

// The first column names output classes, including ones Redex created; the
// member lines list the distinct values of the input classes each absorbed,
// after its own line.
TEST_F(StableClassKeyTest, key_file_lines_list_input_members) {
  auto* a = make_class(runnable("LOuter$1;"));
  auto* twin = make_class(runnable("LOuter$2;"));
  auto* c = make_class(runnable("LOuter$3;", "other"));
  auto* plain = make_class(runnable("LPlain;"));
  auto* d = make_class(runnable("LOuter$4;", "fourth"));
  Scope input{a, twin, c, plain, d};
  auto names = compute_all(input);
  UnorderedSet<const DexClass*> input_classes(input.begin(), input.end());
  // Created by Redex: an unnumbered shape, then a numbered top merger.
  auto* shape = make_class(runnable("LShape;"));
  auto* top = make_class(runnable("LTop$1;"));
  record_merge(shape->get_type(), a);
  record_merge(shape->get_type(), twin);
  record_merge(top->get_type(), shape);
  record_merge(top->get_type(), plain);
  record_merge(top->get_type(), c);

  std::vector<std::string> members{names.at(a).descriptor(),
                                   names.at(c).descriptor(), "LPlain;"};
  std::sort(members.begin(), members.end());
  std::vector<std::pair<std::string, std::string>> expected{{"LTop$1;", "-"}};
  for (const auto& m : members) {
    expected.emplace_back("LTop$1;", m);
  }
  EXPECT_EQ(names.at(a), names.at(twin));
  EXPECT_EQ(key_file_lines({top}, names, input_classes), expected);
  // An unnumbered merger Redex created has `-` too, so no reader takes it
  // for an input class.
  auto* shape2 = make_class(runnable("LShape2;"));
  record_merge(shape2->get_type(), d);
  EXPECT_EQ(key_file_lines({shape2}, names, input_classes),
            (decltype(expected){{"LShape2;", "-"},
                                {"LShape2;", names.at(d).descriptor()}}));
  // An unnumbered input class that absorbed an input class has its
  // descriptor; one that absorbed only classes Redex created has no line.
  auto* host = make_class(runnable("LHost;"));
  auto* e = make_class(runnable("LOuter$5;", "fifth"));
  auto* lone = make_class(runnable("LLone;"));
  Scope input2{host, e, lone};
  auto names2 = compute_all(input2);
  UnorderedSet<const DexClass*> input2_classes(input2.begin(), input2.end());
  record_merge(host->get_type(), e);
  auto* created = make_class(runnable("LCreated;"));
  record_merge(lone->get_type(), created);
  EXPECT_EQ(key_file_lines({host, lone}, names2, input2_classes),
            (decltype(expected){{"LHost;", "LHost;"},
                                {"LHost;", names2.at(e).descriptor()}}));
  // A numbered class that absorbed its twin: its own line only.
  auto* t1 = make_class(runnable("LOuter$6;"));
  auto* t2 = make_class(runnable("LOuter$7;"));
  Scope input3{t1, t2};
  auto names3 = compute_all(input3);
  UnorderedSet<const DexClass*> input3_classes(input3.begin(), input3.end());
  ASSERT_EQ(names3.at(t1), names3.at(t2));
  record_merge(t1->get_type(), t2);
  EXPECT_EQ(key_file_lines({t1}, names3, input3_classes),
            (decltype(expected){{"LOuter$6;", names3.at(t1).descriptor()}}));
}

// Each RedexContext has its own merge record. Querying in a second context
// and destroying it leaves the first context's merges intact.
TEST_F(StableClassKeyTest, merges_belong_to_their_context) {
  auto* a = make_class(runnable("LOuter$1;"));
  auto* shape = make_class(runnable("LShape;"));
  record_merge(shape->get_type(), a);
  auto* first = g_redex;
  {
    RedexContext second;
    g_redex = &second;
    EXPECT_TRUE(merged_members(shape->get_type()).empty());
    EXPECT_EQ(merger_of(a), nullptr);
    g_redex = first;
  }
  EXPECT_EQ(merger_of(a), shape->get_type());
  EXPECT_EQ(merged_members(shape->get_type()),
            (std::vector<const DexClass*>{a}));
}

// Two input classes the map gives one name, `Lp/Base;`, absorbed by two
// survivors: the name identifies neither, so neither survivor lists it.
TEST_F(StableClassKeyTest, key_file_lines_input_name_of_two_inputs) {
  auto* first = make_class(runnable("Lp/a;"));
  auto* second = make_class(runnable("Lp/b;", "other"));
  first->set_deobfuscated_name("Lp/Base;");
  second->set_deobfuscated_name("Lp/Base;");
  auto* s1 = make_class(runnable("LS1;"));
  auto* s2 = make_class(runnable("LS2;", "s2"));
  Scope input{first, second, s1, s2};
  auto names = compute_all(input);
  UnorderedSet<const DexClass*> input_classes(input.begin(), input.end());
  record_merge(s1->get_type(), first);
  record_merge(s2->get_type(), second);
  EXPECT_TRUE(key_file_lines({s1, s2}, names, input_classes).empty());
}

// Two inputs map to `LImpl;`; only one survives and absorbs the uniquely
// named `LBase;`. `LImpl;` identifies neither input, so its own value is `-`,
// and `LBase;` keeps its line.
TEST_F(StableClassKeyTest, key_file_lines_merger_without_an_own_value) {
  auto* impl = make_class(runnable("Lp/a;"));
  auto* gone = make_class(runnable("Lp/b;", "other"));
  impl->set_deobfuscated_name("LImpl;");
  gone->set_deobfuscated_name("LImpl;");
  auto* base = make_class(runnable("LBase;", "base"));
  Scope input{impl, gone, base};
  auto names = compute_all(input);
  UnorderedSet<const DexClass*> input_classes(input.begin(), input.end());
  record_merge(impl->get_type(), base);
  EXPECT_EQ(key_file_lines({impl}, names, input_classes),
            (std::vector<std::pair<std::string, std::string>>{
                {"LImpl;", "-"}, {"LImpl;", "LBase;"}}));
}

// A merger's member lines are in the order of their UTF-8 text: U+FF21
// before U+10400, which modified UTF-8 orders the other way.
TEST_F(StableClassKeyTest, key_file_lines_members_in_utf8_order) {
  auto* bmp = make_class(runnable("L\xef\xbc\xa1;"));
  auto* supplementary =
      make_class(runnable("L\xed\xa0\x81\xed\xb0\x80;", "other"));
  auto* host = make_class(runnable("LHost;", "host"));
  Scope input{bmp, supplementary, host};
  auto names = compute_all(input);
  UnorderedSet<const DexClass*> input_classes(input.begin(), input.end());
  record_merge(host->get_type(), supplementary);
  record_merge(host->get_type(), bmp);
  EXPECT_EQ(key_file_lines({host}, names, input_classes),
            (std::vector<std::pair<std::string, std::string>>{
                {"LHost;", "LHost;"},
                {"LHost;", "L\xef\xbc\xa1;"},
                {"LHost;", "L\xed\xa0\x81\xed\xb0\x80;"}}));
}

// Two output classes share the deobfuscated name `LImpl;`: one absorbed
// `LBase;`, the other absorbed nothing and so has no line of its own. The
// name still has no line, in either order: a join by name would credit
// `LBase;` to both.
TEST_F(StableClassKeyTest, key_file_lines_shared_name_without_lines) {
  auto* impl = make_class(runnable("LImpl;"));
  auto* base = make_class(runnable("LBase;"));
  auto* other = make_class(runnable("Lp/a;", "other"));
  other->set_deobfuscated_name("LImpl;");
  Scope input{impl, base, other};
  auto names = compute_all(input);
  UnorderedSet<const DexClass*> input_classes(input.begin(), input.end());
  record_merge(impl->get_type(), base);
  EXPECT_TRUE(key_file_lines({impl, other}, names, input_classes).empty());
  EXPECT_TRUE(key_file_lines({other, impl}, names, input_classes).empty());
}

// A ProGuard map can restore a Kotlin class name that parses as a stable name
// (`Feed#` plus 86 base32 characters). It gets no line, as an absorbed class
// or as a survivor, so readers never mistake it for one.
TEST_F(StableClassKeyTest, key_file_lines_leave_out_names_read_as_stable) {
  auto* e = make_class(runnable("LOuter$1;"));
  auto* f = make_class(runnable("LOuter$2;", "second"));
  auto* host = make_class(runnable("LHost;"));
  auto* odd = make_class(runnable("Lv/a;", "odd"));
  auto* odd_host = make_class(runnable("Lv/b;", "odd host"));
  Scope input{e, f, host, odd, odd_host};
  auto names = compute_all(input);
  ASSERT_EQ(names.size(), 2u);
  auto looks = names.at(e);
  looks.prefix = "p/Feed";
  odd->set_deobfuscated_name(looks.descriptor());
  looks.body ^= 1;
  odd_host->set_deobfuscated_name(looks.descriptor());
  UnorderedSet<const DexClass*> input_classes(input.begin(), input.end());
  record_merge(host->get_type(), e);
  record_merge(host->get_type(), odd);
  record_merge(odd_host->get_type(), f);
  EXPECT_EQ(key_file_lines({host, odd_host}, names, input_classes),
            (std::vector<std::pair<std::string, std::string>>{
                {"LHost;", "LHost;"}, {"LHost;", names.at(e).descriptor()}}));
}

namespace {

// Keeps the first `equal` base slots and offsets the rest, so two results with
// different offsets agree only on their common unchanged slots.
std::array<uint8_t, SKETCH_SLOTS> slots_like(size_t equal,
                                             size_t offset = 100) {
  std::array<uint8_t, SKETCH_SLOTS> out{};
  for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
    out[j] = static_cast<uint8_t>(j < equal ? j : j + offset);
  }
  return out;
}

std::array<uint8_t, SKETCH_SLOTS> base_slots() { return slots_like(32); }

StableName synthetic_name(uint64_t body,
                          std::array<uint8_t, SKETCH_SLOTS> sketch,
                          std::string prefix = "a/Feed",
                          uint32_t site = 7,
                          uint64_t host = 100) {
  StableName n;
  n.prefix = std::move(prefix);
  n.body = body;
  n.kind = Kind::ANONYMOUS;
  n.site = site;
  n.host = host;
  n.sketch = sketch;
  return n;
}

// The resolutions of `rows` on `build`. Every class of `build` has `items`
// sketch items, unless `items_of` gives it its own count.
std::map<std::string, Resolution> resolve_rows(
    const UnorderedMap<const DexClass*, StableName>& build,
    const std::vector<StableName>& rows,
    ResolveMode mode = ResolveMode::ALL_STEPS,
    uint32_t items = 64,
    const UnorderedMap<const DexClass*, uint32_t>& items_of = {}) {
  std::vector<std::string> texts;
  texts.reserve(rows.size());
  for (const auto& r : rows) {
    texts.push_back(r.descriptor());
  }
  UnorderedMap<const DexClass*, uint32_t> sketch_items;
  for (const auto& [cls, _] : UnorderedIterable(build)) {
    auto own = items_of.find(cls);
    sketch_items.emplace(cls, own == items_of.end() ? items : own->second);
  }
  return resolve(texts, Index(build, sketch_items), mode);
}

} // namespace

TEST_F(StableClassKeyTest, outer_class_of_a_prefix) {
  EXPECT_EQ(outer_class("a/Feed$bind"), "a/Feed");
  EXPECT_EQ(outer_class("a/Feed$"), "a/Feed");
  EXPECT_EQ(outer_class("p$gen/Feed$begin"), "p$gen/Feed");
  EXPECT_EQ(outer_class("a/$Feed$run"), "a/$Feed");
  EXPECT_EQ(outer_class("Feed$bind"), "Feed");
  EXPECT_EQ(outer_class("a/Feed"), "a/Feed");
}

// `compute_all` with sketch item counts: one per named class, as the
// renderer counts them, ready for an `Index`.
TEST_F(StableClassKeyTest, compute_all_counts_sketch_items) {
  auto* a = make_class(runnable("LOuter$1;"));
  auto* b = make_class(runnable("LOuter$2;"));
  Scope scope{a, b};
  UnorderedMap<const DexClass*, uint32_t> items;
  // `compute_all` replaces what the map held.
  auto* c = make_class(runnable("LOther;"));
  items.emplace(a, 999);
  items.emplace(c, 999);
  auto names = compute_all(scope, &items);
  ASSERT_EQ(items.size(), names.size());
  Renderer renderer(scope);
  for (const auto* cls : scope) {
    ASSERT_NE(items.find(cls), items.end());
    EXPECT_EQ(items.at(cls), renderer.render(cls).sketch_tokens.size());
  }
  Index index(names, items);
  EXPECT_EQ(resolve({names.at(a).descriptor()}, index, ResolveMode::ALL_STEPS)
                .begin()
                ->second.match,
            Match::EXACT);
}

TEST_F(StableClassKeyTest, resolver_steps) {
  auto* c1 = make_class(runnable("La/Feed$1;"));
  auto* c2 = make_class(runnable("La/Feed$2;"));
  auto* c3 = make_class(runnable("La/Feed$start$1;"));
  auto resolve_one = [](const UnorderedMap<const DexClass*, StableName>& build,
                        const std::vector<StableName>& rows,
                        ResolveMode mode = ResolveMode::ALL_STEPS,
                        uint32_t items = 64) {
    return resolve_rows(build, rows, mode, items).at(rows[0].descriptor());
  };

  // Lone candidate: taken when 2 of its 32 slots equal the row's (it needs
  // neither half the slots nor a margin); refused with fewer, and the row gets
  // no class.
  auto res = resolve_one({{c1, synthetic_name(2, slots_like(2))}},
                         {synthetic_name(1, base_slots())});
  EXPECT_EQ(res.match, Match::SITE);
  EXPECT_EQ(res.classes, std::vector<const DexClass*>{c1});
  for (size_t equal : {0u, 1u}) {
    res = resolve_one({{c1, synthetic_name(2, slots_like(equal))}},
                      {synthetic_name(1, base_slots())});
    EXPECT_EQ(res.match, Match::AMBIGUOUS) << equal;
    EXPECT_TRUE(res.classes.empty()) << equal;
  }

  // A claimed clear best match: a duplicate, never redirected to the
  // runner-up, which agrees with the row on 22 of 32 slots and would be a
  // clear pick on its own.
  res = resolve_one(
      {{c1, synthetic_name(9, slots_like(30))},
       {c2, synthetic_name(3, slots_like(22, 50))}},
      {synthetic_name(1, base_slots()), synthetic_name(9, slots_like(30))});
  EXPECT_EQ(res.match, Match::DUPLICATE);
  EXPECT_TRUE(res.classes.empty());
  res = resolve_one({{c1, synthetic_name(9, slots_like(0))},
                     {c2, synthetic_name(3, slots_like(22, 50))}},
                    {synthetic_name(1, base_slots())});
  EXPECT_EQ(res.match, Match::SKETCH);
  EXPECT_EQ(res.classes, std::vector<const DexClass*>{c2});

  // A claimed best inside a tie: ambiguous.
  res = resolve_one(
      {{c1, synthetic_name(8, slots_like(20))},
       {c2, synthetic_name(9, slots_like(20))}},
      {synthetic_name(1, base_slots()), synthetic_name(8, slots_like(20))});
  EXPECT_EQ(res.match, Match::AMBIGUOUS);

  res = resolve_one({{c1, synthetic_name(8, slots_like(24))},
                     {c2, synthetic_name(9, slots_like(8))}},
                    {synthetic_name(1, base_slots())});
  EXPECT_EQ(res.match, Match::SKETCH);
  EXPECT_EQ(res.classes, std::vector<const DexClass*>{c1});
  res = resolve_one({{c1, synthetic_name(8, slots_like(24))},
                     {c2, synthetic_name(9, slots_like(22))}},
                    {synthetic_name(1, base_slots())});
  EXPECT_EQ(res.match, Match::AMBIGUOUS);

  // A 6-slot lead (0.19) is a pick at 64 items. At 6 items the margin is
  // 2 / (6 + 2) = 0.25, so 6 slots fail and 9 slots (0.28) pass.
  UnorderedMap<const DexClass*, StableName> close = {
      {c1, synthetic_name(8, slots_like(27))},
      {c2, synthetic_name(9, slots_like(21))}};
  res = resolve_one(close, {synthetic_name(1, base_slots())});
  EXPECT_EQ(res.match, Match::SKETCH);
  res = resolve_one(close, {synthetic_name(1, base_slots())},
                    ResolveMode::ALL_STEPS, 6);
  EXPECT_EQ(res.match, Match::AMBIGUOUS);
  res =
      resolve_one({{c1, synthetic_name(8, slots_like(27))},
                   {c2, synthetic_name(9, slots_like(18))}},
                  {synthetic_name(1, base_slots())}, ResolveMode::ALL_STEPS, 6);
  EXPECT_EQ(res.match, Match::SKETCH);
  EXPECT_EQ(res.classes, std::vector<const DexClass*>{c1});
  // Only the best class's item count sets the margin: with 64 items on the best
  // class and 6 on the runner-up the lead passes; with the counts swapped it
  // fails.
  auto lead = [&](uint32_t best_items, uint32_t runner_up_items) {
    return resolve_rows(close, {synthetic_name(1, base_slots())},
                        ResolveMode::ALL_STEPS, 64,
                        {{c1, best_items}, {c2, runner_up_items}})
        .at(synthetic_name(1, base_slots()).descriptor())
        .match;
  };
  EXPECT_EQ(lead(64, 6), Match::SKETCH);
  EXPECT_EQ(lead(6, 64), Match::AMBIGUOUS);

  // Outer, only when the row's site has no class.
  res = resolve_one(
      {{c3, synthetic_name(5, base_slots(), "a/Feed$start", 99, 100)}},
      {synthetic_name(1, base_slots(), "a/Feed$begin", 7, 100)});
  EXPECT_EQ(res.match, Match::OUTER);
  EXPECT_EQ(res.classes, std::vector<const DexClass*>{c3});
  // Not when another row has that outer class and host, nor when two classes
  // of the outer class have it.
  res = resolve_one(
      {{c3, synthetic_name(5, base_slots(), "a/Feed$start", 99, 100)}},
      {synthetic_name(1, base_slots(), "a/Feed$begin", 7, 100),
       synthetic_name(2, base_slots(), "a/Feed$go", 8, 100)});
  EXPECT_EQ(res.match, Match::UNMATCHED);
  res = resolve_one(
      {{c3, synthetic_name(5, base_slots(), "a/Feed$start", 99, 100)},
       {c1, synthetic_name(6, base_slots(), "a/Feed$stop", 98, 100)}},
      {synthetic_name(1, base_slots(), "a/Feed$begin", 7, 100)});
  EXPECT_EQ(res.match, Match::UNMATCHED);

  // Two rows compete for one class. If their scores are within the margin,
  // neither gets it; otherwise only the higher-scoring row does. Row order
  // changes neither result. A dropped row gets no class.
  auto resolve_all = [](const UnorderedMap<const DexClass*, StableName>& build,
                        const std::vector<StableName>& rows) {
    auto out = resolve_rows(build, rows);
    std::vector<Match> matches;
    matches.reserve(rows.size());
    for (const auto& r : rows) {
      const auto& res = out.at(r.descriptor());
      matches.push_back(res.match);
      bool placed = res.match == Match::EXACT || res.match == Match::SITE ||
                    res.match == Match::SKETCH || res.match == Match::OUTER;
      EXPECT_EQ(res.classes.empty(), !placed) << r.str();
    }
    return matches;
  };
  UnorderedMap<const DexClass*, StableName> one_class{
      {c1, synthetic_name(9, slots_like(24))}};
  auto best = synthetic_name(1, base_slots());
  auto close_rival = synthetic_name(2, slots_like(23, 50));
  auto far_rival = synthetic_name(3, slots_like(16, 50));
  EXPECT_EQ(resolve_all(one_class, {best, close_rival}),
            (std::vector<Match>{Match::AMBIGUOUS, Match::AMBIGUOUS}));
  EXPECT_EQ(resolve_all(one_class, {close_rival, best}),
            (std::vector<Match>{Match::AMBIGUOUS, Match::AMBIGUOUS}));
  EXPECT_EQ(resolve_all(one_class, {best, far_rival}),
            (std::vector<Match>{Match::SKETCH, Match::AMBIGUOUS}));
  EXPECT_EQ(resolve_all(one_class, {far_rival, best}),
            (std::vector<Match>{Match::AMBIGUOUS, Match::SKETCH}));
  // Below the floor (15 of 32 slots), even with no close rival.
  EXPECT_EQ(resolve_all({{c1, synthetic_name(9, slots_like(15))}},
                        {best, synthetic_name(4, slots_like(0, 50))}),
            (std::vector<Match>{Match::AMBIGUOUS, Match::AMBIGUOUS}));
  // A claimed class with no runner-up: the row drops as `DUPLICATE` when the
  // class is its clear match (16 of 32 slots), as `AMBIGUOUS` below the
  // floor (15).
  for (const auto& [equal, expected] :
       {std::pair<size_t, Match>{16, Match::DUPLICATE},
        std::pair<size_t, Match>{15, Match::AMBIGUOUS}}) {
    auto claimant = synthetic_name(9, slots_like(equal));
    EXPECT_EQ(resolve_all({{c1, claimant}}, {claimant, best}),
              (std::vector<Match>{Match::EXACT, expected}))
        << equal;
  }
  // A row repeated in a list is one row, not its own rival.
  EXPECT_EQ(resolve_all({{c1, synthetic_name(2, slots_like(2))}}, {best, best}),
            (std::vector<Match>{Match::SITE, Match::SITE}));
  // A refused lone class stays unclaimed, so another row whose site has no
  // class can take it in the outer step: here the only class of `a/Feed` with
  // host 200, and that row is the only one with it.
  EXPECT_EQ(
      resolve_all({{c1, synthetic_name(2, slots_like(1), "a/Feed", 7, 200)}},
                  {synthetic_name(1, base_slots(), "a/Feed", 7, 100),
                   synthetic_name(3, slots_like(1), "a/Feed$go", 8, 200)}),
      (std::vector<Match>{Match::AMBIGUOUS, Match::OUTER}));
  // A row whose site has classes never takes the outer step, even when it is
  // ambiguous there and the outer step would find one class; the same row
  // without the site's classes takes the outer step. The site's classes have
  // other hosts, so the host has one candidate either way.
  auto renamed_site = synthetic_name(1, base_slots(), "a/Feed$begin", 7, 100);
  auto outer = synthetic_name(5, base_slots(), "a/Feed$start", 99, 100);
  EXPECT_EQ(
      resolve_all(
          {{c1, synthetic_name(8, slots_like(24), "a/Feed$begin", 7, 101)},
           {c2, synthetic_name(9, slots_like(24), "a/Feed$begin", 7, 102)},
           {c3, outer}},
          {renamed_site}),
      std::vector<Match>{Match::AMBIGUOUS});
  EXPECT_EQ(resolve_all({{c3, outer}}, {renamed_site}),
            std::vector<Match>{Match::OUTER});
  // The outer step skips a class another row's exact match claimed.
  EXPECT_EQ(
      resolve_all(
          {{c3, synthetic_name(5, base_slots(), "a/Feed$start", 99, 100)}},
          {synthetic_name(1, base_slots(), "a/Feed$begin", 7, 100),
           synthetic_name(5, base_slots(), "a/Feed$start", 99, 555)}),
      (std::vector<Match>{Match::UNMATCHED, Match::EXACT}));
  // Nor a class another row's site step took.
  EXPECT_EQ(
      resolve_all(
          {{c3, synthetic_name(5, base_slots(), "a/Feed$start", 99, 100)}},
          {synthetic_name(1, base_slots(), "a/Feed$begin", 7, 100),
           synthetic_name(6, base_slots(), "a/Feed$start", 99, 555)}),
      (std::vector<Match>{Match::UNMATCHED, Match::SITE}));

  UnorderedMap<const DexClass*, uint32_t> items{{c1, 64}};
  UnorderedMap<const DexClass*, StableName> one{
      {c1, synthetic_name(1, base_slots())}};
  auto malformed = synthetic_name(1, base_slots()).descriptor();
  malformed.insert(malformed.size() - 1, "a");
  EXPECT_EQ(resolve({malformed}, Index(one, items), ResolveMode::ALL_STEPS)
                .at(malformed)
                .match,
            Match::UNMATCHED);

  // The exact step alone does not take the lone candidate the full mode takes.
  res = resolve_one({{c1, synthetic_name(2, slots_like(2))}},
                    {synthetic_name(1, base_slots())}, ResolveMode::EXACT_ONLY);
  EXPECT_EQ(res.match, Match::UNMATCHED);
  res = resolve_one({{c1, synthetic_name(1, base_slots())},
                     {c2, synthetic_name(1, base_slots())}},
                    {synthetic_name(1, base_slots())}, ResolveMode::EXACT_ONLY);
  EXPECT_EQ(res.match, Match::EXACT);
  EXPECT_EQ(res.classes, (std::vector<const DexClass*>{c1, c2}));
}

// Exact twins that a ProGuard map gives one input class name come in the
// order of their names in the input dex.
TEST_F(StableClassKeyTest, twins_with_one_input_name_order_by_dex_name) {
  auto* c9 = make_class(runnable("La/Feed$9;"));
  auto* c8 = make_class(runnable("La/Feed$8;"));
  c9->set_deobfuscated_name("La/Feed$1;");
  c8->set_deobfuscated_name("La/Feed$1;");
  auto row = synthetic_name(1, base_slots());
  auto res = resolve_rows({{c9, row}, {c8, row}}, {row}).at(row.descriptor());
  EXPECT_EQ(res.match, Match::EXACT);
  EXPECT_EQ(res.classes, (std::vector<const DexClass*>{c8, c9}));
}

// A ProGuard map can restore a name dex cannot spell, such as the lambda
// `p.Feed!$bind$1` of a Kotlin class named `Feed!`. Its stable name still
// matches exactly in the build that wrote it.
TEST_F(StableClassKeyTest, prefix_with_a_character_dex_forbids_matches) {
  auto* cls = make_class(runnable("Lv/a;"));
  cls->set_deobfuscated_name("Lp/Feed!$bind$1;");
  Scope scope{cls};
  UnorderedMap<const DexClass*, uint32_t> items;
  auto names = compute_all(scope, &items);
  ASSERT_EQ(names.size(), 1u);
  auto row = names.at(cls).descriptor();
  auto res = resolve({row}, Index(names, items), ResolveMode::EXACT_ONLY);
  EXPECT_EQ(res.at(row).match, Match::EXACT);
  EXPECT_EQ(res.at(row).classes, std::vector<const DexClass*>{cls});
}
