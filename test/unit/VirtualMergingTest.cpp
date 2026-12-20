/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>

#include "ApiLevelChecker.h"
#include "BaselineProfile.h"
#include "CppUtil.h"
#include "Creators.h"
#include "Debug.h"
#include "DedupVirtualMethods.h"
#include "DexClass.h"
#include "DexStore.h"
#include "Dominators.h"
#include "IRAssembler.h"
#include "MethodProfiles.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "ScopedCFG.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "VirtualMerging.h"

class VirtualMergingTest : public RedexTest {
 public:
  void SetUp() override {
    // Hierarchy:
    //                          LA;
    //        LA1;              LA2;               LA3;
    // LA11; LA12; LA13;  LA21; LA22; LA23;  LA31; LA32; LA33;

    auto make_class = [&](size_t idx,
                          const DexClass* super_class,
                          const char* name,
                          int32_t foo_val,
                          int32_t bar_val) {
      auto* const type = DexType::make_type(name);
      ClassCreator cls_creator(type);
      cls_creator.set_super(super_class != nullptr ? super_class->get_type()
                                                   : type::java_lang_Object());
      auto* ctor = DexMethod::make_method(std::string(name) + ".<init>:()V")
                       ->make_concrete(ACC_PUBLIC, false);
      cls_creator.add_method(ctor);
      if (ctor->get_code() != nullptr) {
        ctor->get_code()->build_cfg();
      }
      // Should add a super call here, but...

      auto make_code = [](int32_t val, auto mref, float sb_val,
                          float sb_appear100) {
        std::string src = R"(
            (
              (load-param-object v1)
              (.src_block "Y" 0 (V A))
              (const v0 X)
              (return v0)
            ))";
        src.replace(src.find('X'), 1, std::to_string(val));
        src.replace(src.find('V'), 1, std::to_string(sb_val));
        src.replace(src.find('A'), 1, std::to_string(sb_appear100));
        src.replace(src.find('Y'), 1, show(mref));
        return assembler::ircode_from_string(src);
      };
      // Deliberately keep the source-block `val` (here == idx, up to 33) larger
      // than `appear100` (idx/100, at most 0.33). This asymmetry is what the
      // MergedFooAppear100NotPollutedByVal regression relies on to catch a
      // merge that maxes appear100 against the val field.
      auto* foo_ref = DexMethod::make_method(std::string(name) + ".foo:()I");
      auto* foo = foo_ref->make_concrete(
          ACC_PUBLIC,
          make_code(foo_val,
                    foo_ref,
                    /*sb_val=*/static_cast<float>(idx),
                    /*sb_appear100=*/static_cast<float>(idx) / 100.0f),
          /*is_virtual=*/true);
      cls_creator.add_method(foo);
      foo->get_code()->build_cfg();
      auto* bar_ref = DexMethod::make_method(std::string(name) + ".bar:()I");
      auto* bar = bar_ref->make_concrete(
          ACC_PUBLIC,
          make_code(bar_val,
                    bar_ref,
                    /*sb_val=*/static_cast<float>(idx),
                    /*sb_appear100=*/static_cast<float>(idx) / 100.0f),
          /*is_virtual=*/true);
      cls_creator.add_method(bar);
      bar->get_code()->build_cfg();
      DexClass* res = cls_creator.create();
      if (super_class != nullptr) {
        subtypes[super_class].push_back(res);
      }
      auto it = types.emplace(idx, res);
      redex_assert(it.second);
      return res;
    };

    auto* a = make_class(0, nullptr, "LA;", 0, 0);

    auto* a1 = make_class(1, a, "LA1;", 1, -1);
    /* auto a11 = */ make_class(11, a1, "LA11;", 11, -11);
    /* auto a12 = */ make_class(12, a1, "LA12;", 12, -12);
    /* auto a13 = */ make_class(13, a1, "LA13;", 13, -13);

    auto* a2 = make_class(2, a, "LA2;", 2, -2);
    /* auto a21 = */ make_class(21, a2, "LA21;", 21, -21);
    /* auto a22 = */ make_class(22, a2, "LA22;", 22, -22);
    /* auto a23 = */ make_class(23, a2, "LA23;", 23, -23);

    auto* a3 = make_class(3, a, "LA3;", 3, -3);
    /* auto a31 = */ make_class(31, a3, "LA31;", 31, -31);
    /* auto a32 = */ make_class(32, a3, "LA32;", 32, -32);
    /* auto a33 = */ make_class(33, a3, "LA33;", 33, -33);

    stores = DexStoresVector{};
    stores.emplace_back("store");
    // Need to be in one vector to be "same dex.""
    std::vector<DexClass*> tmp;
    std::transform(
        types.begin(), types.end(), std::back_inserter(tmp),
        [](const auto& p) { return const_cast<DexClass*>(p.second); });
    stores[0].add_classes(tmp);
  }

  const DexMethod* get_method(size_t idx, const char* name) {
    for (auto* m : types.at(idx)->get_vmethods()) {
      if (m->get_name()->str() == name) {
        return m;
      }
    }
    return nullptr;
  }

  const DexType* get_type(size_t idx) { return types.at(idx)->get_type(); }

  struct OptFail {
    std::optional<::testing::AssertionResult> fail{std::nullopt};

    ::testing::AssertionResult& add_fail() {
      if (!fail) {
        fail = ::testing::AssertionFailure();
      }
      return *fail;
    }

    // NOLINTNEXTLINE(google-explicit-constructor)
    operator bool() const { return fail.operator bool(); }

    ::testing::AssertionResult result() {
      if (fail) {
        return *fail;
      }
      return ::testing::AssertionSuccess();
    }
  };

  // A dominator check tests ordering without having to be totally explicit and
  // at the whim of block linearization.
  ::testing::AssertionResult instanceof_dominators(
      const DexMethod* m,
      const std::vector<std::vector<const DexType*>>& order) {
    cfg::ScopedCFG cfg(const_cast<DexMethod*>(m)->get_code());

    auto all_types = [&]() {
      std::unordered_set<const DexType*> ret;
      for (const auto& v : order) {
        ret.insert(v.begin(), v.end());
      }
      return ret;
    }();

    std::unordered_map<const DexType*, cfg::Block*> all_blocks;
    {
      std::unordered_set<const DexType*> found;
      for (auto it = cfg::ConstInstructionIterator(*cfg, true); !it.is_end();
           ++it) {
        if (it->insn->opcode() == OPCODE_INSTANCE_OF) {
          auto* t = it->insn->get_type();
          if (all_types.count(t) != 0) {
            if (found.count(t) != 0u) {
              return ::testing::AssertionFailure()
                     << "Found type " << show(t) << " twice";
            }
            found.insert(t);
            all_blocks.emplace(t, it.block());
          }
        }
      }
      auto missing = all_types;
      std::erase_if(missing, [&found](auto t) { return found.count(t) != 0; });
      if (!missing.empty()) {
        auto ret = ::testing::AssertionFailure();
        ret << "Did not find type-check(s) for";
        for (const auto* t : missing) {
          ret << " " << show(t);
        }
        return ret;
      }
    };

    auto dom = dominators::SimpleFastDominators<cfg::GraphInterface>(*cfg);

    OptFail fail;

    for (const auto& v : order) {
      cfg::Block* last_block = nullptr;
      const DexType* last_type = nullptr;
      for (const auto* t : v) {
        auto* b = all_blocks.at(t);
        if (last_block == nullptr) {
          last_block = b;
          last_type = t;
          continue;
        }
        if (last_block == b) {
          fail.add_fail() << "\n"
                          << show(last_type) << " & " << show(t)
                          << " in same block";
          continue;
        }

        while (b != nullptr && last_block != b) {
          auto* next = dom.get_idom(b);
          if (next == b) {
            next = nullptr;
          }
          b = next;
        }

        if (last_block != b) {
          fail.add_fail() << "\n"
                          << show(last_type) << " does not dominate "
                          << show(t);
          continue;
        }

        last_block = all_blocks.at(t);
        last_type = t;
      }
    }

    return fail.result();
  }

  // Test that all `if` instructions after `instance-of` or the given opcode.
  ::testing::AssertionResult test_if_direction(const DexMethod* m,
                                               IROpcode expected) {
    cfg::ScopedCFG cfg(const_cast<DexMethod*>(m)->get_code());
    OptFail fail;
    for (auto* b : cfg->blocks()) {
      // Check if there's an INSTANCE_OF here.
      if (!b->contains_opcode(OPCODE_INSTANCE_OF)) {
        continue;
      }
      if (b->get_last_insn()->insn->opcode() != expected) {
        fail.add_fail() << "\nBlock " << b->id() << " ends with "
                        << show(b->get_last_insn()->insn);
      }
    }
    return fail.result();
  }

  // A static method `use` of `holder` that calls `handle`, a tool-generated
  // method handle of a method `()I` of `receiver`, with its argument.
  static DexMethod* make_method_handle_user(const std::string& holder,
                                            const std::string& handle,
                                            const std::string& receiver) {
    const std::string code =
        "((load-param-object v1)"
        "(const-method-handle " +
        handle +
        ")"
        "(move-result-pseudo-object v0)"
        "(invoke-polymorphic (v0 v1) "
        "\"Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/"
        "Object;)Ljava/lang/Object;\" \"(" +
        receiver +
        ")I\")"
        "(return-void))";
    auto* use = DexMethod::make_method(holder + ".use:(" + receiver + ")V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                    assembler::ircode_from_string(code),
                                    /*is_virtual=*/false);
    use->get_code()->build_cfg();
    return use;
  }

  // Adds a class `LUser;` with a `make_method_handle_user` method.
  void add_method_handle_user(const std::string& handle,
                              const std::string& receiver) {
    ClassCreator cls_creator(DexType::make_type("LUser;"));
    cls_creator.set_super(type::java_lang_Object());
    cls_creator.add_method(make_method_handle_user("LUser;", handle, receiver));
    // In the dex of the other classes, as VirtualMerging does not merge across
    // dexes or out of the primary dex of several.
    stores[0].get_dexen().front().push_back(cls_creator.create());
  }

  void run_virtual_merging() {
    auto scope = build_class_scope(stores);
    api::LevelChecker::init(19, scope);
    inliner::InlinerConfig inliner_config;
    inliner_config.populate(scope);
    VirtualMerging vm{stores, conf, inliner_config, 100};
    vm.run(method_profiles::MethodProfiles{},
           VirtualMerging::Strategy::kLexicographical,
           VirtualMerging::InsertionStrategy::kJumpTo);
  }

  void set_code(size_t idx, const char* name, std::unique_ptr<IRCode> code) {
    auto* method = const_cast<DexMethod*>(get_method(idx, name));
    method->set_code(std::move(code));
    method->get_code()->build_cfg();
  }

  ConfigFiles conf = ConfigFiles(Json::nullValue);

 protected:
  std::unordered_map<size_t, const DexClass*> types;
  std::unordered_map<const DexClass*, std::vector<const DexClass*>> subtypes;

  DexStoresVector stores;
};

TEST_F(VirtualMergingTest, DedupPreservesOverrideProfile) {
  auto* ancestor = const_cast<DexMethod*>(get_method(0, "foo"));
  auto* override = const_cast<DexMethod*>(get_method(1, "foo"));
  override->set_code(assembler::ircode_from_string(R"(
    ((load-param-object v1) (const v0 0) (return v0))
  )"));
  override->get_code()->build_cfg();
  method_profiles::Stats hot_stats{100.0, 10.0, 0.0, 21};
  Json::Value json;
  json["update_method_profiles_stats"] = true;
  ConfigFiles config(json);
  config.get_method_profiles() = method_profiles::MethodProfiles::initialize(
      "manual_hot", {{override, hot_stats}});
  config.parse_global_config();
  auto tmp_dir = redex::make_tmp_dir("virtual_dedup_profiles_test_%%%%%%%%");
  config.set_outdir(tmp_dir.path);
  VirtualMergingPass pass;
  PassManager manager({&pass}, config, RedexOptions{});

  manager.run_passes(stores, config);

  EXPECT_EQ(get_method(1, "foo"), nullptr);
  auto profile =
      config.get_method_profiles().get_method_stat("manual_hot", ancestor);
  ASSERT_TRUE(profile.has_value());
  EXPECT_EQ(*profile, hot_stats);
  auto baseline = baseline_profiles::get_default_baseline_profile(
      build_class_scope(stores),
      {{"default", {}}},
      config.get_method_profiles(),
      /* coldstart_classes */ {},
      baseline_profiles::get_dex2oat_model(config,
                                           /* registers_allocated */ false));
  EXPECT_TRUE(baseline_profiles::dex2oat_compiles(
      baseline,
      ancestor,
      baseline_profiles::get_dex2oat_model(config,
                                           /* registers_allocated */ false)));
}

// `LA1;.foo` and `LA11;.foo` have the same code, which calls `LA1;.bar`
// through an invoke-direct method handle. What such a handle runs depends on
// the class that holds it: in `LA1;` it runs `LA1;.bar`, in `LA11;` it runs
// `LA11;.bar` on Android 9 and `LA;.bar` on Android 10 and later. So
// `LA11;.foo` is not a copy of `LA1;.foo`, and it stays.
TEST_F(VirtualMergingTest, DedupKeepsCodeWithMethodHandleThatCallsLikeSuper) {
  const std::string code = R"((
    (load-param-object v1)
    (const-method-handle invoke-direct "LA1;.bar:()I")
    (move-result-pseudo-object v0)
    (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LA1;)I")
    (move-result v2)
    (return v2)
  ))";
  // Code that a dex file holds shares its method handle items.
  auto a1_code = assembler::ircode_from_string(code);
  auto a11_code = std::make_unique<IRCode>(*a1_code);
  set_code(1, "foo", std::move(a1_code));
  set_code(11, "foo", std::move(a11_code));

  dedup_vmethods::dedup(stores);

  EXPECT_NE(get_method(11, "foo"), nullptr);
}

// `LA1;.foo` and `LA11;.foo` have the same code, which holds an invoke-custom.
// Its bootstrap method receives a lookup in the class of the code that holds
// it, so `LA11;.foo` is not a copy of `LA1;.foo`, and it stays.
TEST_F(VirtualMergingTest, DedupKeepsCodeWithInvokeCustom) {
  auto a1_code = assembler::ircode_from_string(R"((
    (load-param-object v1)
    (invoke-static () "LA1;.placeholder:()V")
    (const v0 1)
    (return v0)
  ))");
  redex::make_invoke_custom(a1_code.get(), "run", "()V");
  // Code that a dex file holds shares its call site items.
  auto a11_code = std::make_unique<IRCode>(*a1_code);
  set_code(1, "foo", std::move(a1_code));
  set_code(11, "foo", std::move(a11_code));

  dedup_vmethods::dedup(stores);

  EXPECT_NE(get_method(11, "foo"), nullptr);
}

// `LA11;.foo` has the same code as `LA1;.foo`, but an invoke-direct method
// handle of `LA1;.foo` in `LA111;` can run it: Android 9 runs `LA111;`'s
// implementation, `LA11;.foo`, and Android 10 and later run `LA;.foo`. Without
// `LA11;.foo`, every version would run `LA1;.foo`, so it stays.
TEST_F(VirtualMergingTest, DedupKeepsMethodThatAMethodHandleCanRun) {
  const char* code = R"((
    (load-param-object v1)
    (const v0 1)
    (return v0)
  ))";
  set_code(1, "foo", assembler::ircode_from_string(code));
  set_code(11, "foo", assembler::ircode_from_string(code));
  ClassCreator a111(DexType::make_type("LA111;"));
  a111.set_super(DexType::make_type("LA11;"));
  auto* use = assembler::method_from_string(R"(
    (method (public) "LA111;.use:()I"
     (
      (load-param-object v1)
      (const-method-handle invoke-direct "LA1;.foo:()I")
      (move-result-pseudo-object v0)
      (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LA1;)I")
      (move-result v2)
      (return v2)
     )
    )
  )");
  use->get_code()->build_cfg();
  a111.add_method(use);
  stores[0].add_classes({a111.create()});

  dedup_vmethods::dedup(stores);

  EXPECT_NE(get_method(11, "foo"), nullptr);
}

// `LA11;.foo` has the same code as `LA1;.foo`, but a method handle in a static
// field value names it, and cannot be redirected to `LA1;.foo`: on Android 8.1
// and 9 its type would begin with `LA1;`. So `LA11;.foo` stays.
TEST_F(VirtualMergingTest, DedupKeepsOverrideThatAMethodHandleNames) {
  const char* code = R"((
    (load-param-object v1)
    (const v0 1)
    (return v0)
  ))";
  set_code(1, "foo", assembler::ircode_from_string(code));
  set_code(11, "foo", assembler::ircode_from_string(code));
  ClassCreator user(DexType::make_type("LUser;"));
  user.set_super(type::java_lang_Object());
  auto* field =
      DexField::make_field("LUser;.HANDLE:Ljava/lang/invoke/MethodHandle;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::make_unique<DexEncodedValueMethodHandle>(
                  redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_INSTANCE,
                                            "LA11;.foo:()I")));
  user.add_field(field);
  stores[0].add_classes({user.create()});

  dedup_vmethods::dedup(stores);

  EXPECT_NE(get_method(11, "foo"), nullptr);
  EXPECT_EQ(redex::encoded_value_as<DexEncodedValueMethodHandle>(
                field->get_static_value())
                ->methodhandle()
                ->methodref(),
            get_method(11, "foo"));
}

// A method handle names `LA1;.foo`. Merging would remove `LA1;.foo`, and the
// handle cannot be remapped to `LA;.foo` like an invoke-virtual: its method
// type takes its receiver from the class it names. So `LA1;.foo` stays.
TEST_F(VirtualMergingTest, KeepsOverrideThatMethodHandleNames) {
  add_method_handle_user(R"(invoke-instance "LA1;.foo:()I")", "LA1;");

  run_virtual_merging();

  EXPECT_NE(get_method(1, "foo"), nullptr);
  EXPECT_EQ(get_method(2, "foo"), nullptr);
}

// The same for a method handle that a static field value holds, which no code
// holds. The other overrides of `foo` still merge.
TEST_F(VirtualMergingTest, KeepsOverrideThatStaticValueMethodHandleNames) {
  ClassCreator cls_creator(DexType::make_type("LUser;"));
  cls_creator.set_super(type::java_lang_Object());
  cls_creator.add_field(
      DexField::make_field("LUser;.HANDLE:Ljava/lang/invoke/MethodHandle;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::make_unique<DexEncodedValueMethodHandle>(
                  redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_INSTANCE,
                                            "LA1;.foo:()I"))));
  stores[0].get_dexen().front().push_back(cls_creator.create());

  run_virtual_merging();

  EXPECT_NE(get_method(1, "foo"), nullptr);
  EXPECT_EQ(get_method(11, "foo"), nullptr);
  EXPECT_EQ(get_method(2, "foo"), nullptr);
}

// A method handle names `foo` through `LA14;`, which inherits it from `LA1;`,
// so the handle resolves to `LA1;.foo`, which stays.
TEST_F(VirtualMergingTest, KeepsOverrideThatMethodHandleResolvesTo) {
  ClassCreator a14(DexType::make_type("LA14;"));
  a14.set_super(types.at(1)->get_type());
  stores[0].get_dexen().front().push_back(a14.create());
  add_method_handle_user(R"(invoke-instance "LA14;.foo:()I")", "LA14;");

  run_virtual_merging();

  EXPECT_NE(get_method(1, "foo"), nullptr);
  EXPECT_EQ(get_method(11, "foo"), nullptr);
  EXPECT_EQ(get_method(2, "foo"), nullptr);
}

// `LA1;` calls its own `LA1;.bar` through an invoke-direct method handle,
// which runs `LA1;.bar` without virtual dispatch on every ART version, also on
// an `LA11;`. Merged into `LA;.bar`, it would dispatch on the receiver. So the
// virtual scope of `bar` is not merged, as with an invoke-super.
TEST_F(VirtualMergingTest, SkipsVirtualScopeThatMethodHandleCallsLikeSuper) {
  const_cast<DexClass*>(types.at(1))
      ->add_method(make_method_handle_user(
          "LA1;", R"(invoke-direct "LA1;.bar:()I")", "LA1;"));

  run_virtual_merging();

  for (size_t idx : {1, 11, 2, 21}) {
    EXPECT_NE(get_method(idx, "bar"), nullptr) << idx;
  }
  EXPECT_EQ(get_method(1, "foo"), nullptr);
}

// `LM;` calls its own `LM;.baz` through an invoke-direct method handle, which
// runs `LM;.baz` without virtual dispatch, also on an `LS;`. `LM;`'s
// superclass has `baz` only from the interface `LG;`, whose default method a
// Super search from there finds. `LS;.baz` must not be merged into `LM;.baz`.
TEST_F(VirtualMergingTest,
       KeepsOverrideOfMethodThatMethodHandleCallsLikeSuper) {
  create_object_class();
  auto make_vmethod = [](const std::string& name, int32_t val) {
    auto* method = assembler::method_from_string(
        "(method (public) \"" + name + "\" ((load-param-object v1) (const v0 " +
        std::to_string(val) + ") (return v0)))");
    method->get_code()->build_cfg();
    return method;
  };
  auto* g_type = DexType::make_type("LG;");
  ClassCreator g_creator(g_type);
  g_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  g_creator.set_super(type::java_lang_Object());
  g_creator.add_method(make_vmethod("LG;.baz:()I", 0));
  auto* b_type = DexType::make_type("LB;");
  ClassCreator b_creator(b_type);
  b_creator.set_super(type::java_lang_Object());
  b_creator.add_interface(g_type);
  auto* m_type = DexType::make_type("LM;");
  ClassCreator m_creator(m_type);
  m_creator.set_super(b_type);
  m_creator.add_method(make_vmethod("LM;.baz:()I", 1));
  m_creator.add_method(
      make_method_handle_user("LM;", R"(invoke-direct "LM;.baz:()I")", "LM;"));
  ClassCreator s_creator(DexType::make_type("LS;"));
  s_creator.set_super(m_type);
  auto* s_baz = make_vmethod("LS;.baz:()I", 2);
  s_creator.add_method(s_baz);
  auto* s_cls = s_creator.create();
  auto& dex = stores[0].get_dexen().front();
  dex.push_back(g_creator.create());
  dex.push_back(b_creator.create());
  dex.push_back(m_creator.create());
  dex.push_back(s_cls);

  run_virtual_merging();

  const auto& s_vmethods = s_cls->get_vmethods();
  EXPECT_NE(std::find(s_vmethods.begin(), s_vmethods.end(), s_baz),
            s_vmethods.end());
}

// The invoke-super in `LY;.baz` runs the default method `LG;.baz`, which no
// merged override can change, so other methods named `baz` stay mergeable:
// `LQ;.baz` is merged into `LP;.baz`.
TEST_F(VirtualMergingTest, MergesNameWhoseInvokeSuperRunsDefaultMethod) {
  create_object_class();
  auto make_class = [](const std::string& name, const DexType* super_type,
                       const std::string& baz_code) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(const_cast<DexType*>(super_type));
    auto* baz = assembler::method_from_string("(method (public) \"" + name +
                                              ".baz:()I\" (" + baz_code + "))");
    baz->get_code()->build_cfg();
    creator.add_method(baz);
    return creator;
  };
  const std::string const_code =
      "(load-param-object v1) (const v0 1) "
      "(return v0)";
  auto g_creator = make_class("LG;", type::java_lang_Object(), const_code);
  g_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* g_type = DexType::make_type("LG;");
  ClassCreator x_creator(DexType::make_type("LX;"));
  x_creator.set_super(type::java_lang_Object());
  x_creator.add_interface(g_type);
  auto y_creator = make_class("LY;", DexType::make_type("LX;"),
                              "(load-param-object v1) "
                              "(invoke-super (v1) \"LX;.baz:()I\") "
                              "(move-result v0) (return v0)");
  auto p_creator = make_class("LP;", type::java_lang_Object(), const_code);
  auto q_creator = make_class("LQ;", DexType::make_type("LP;"),
                              "(load-param-object v1) (const v0 2) "
                              "(return v0)");
  auto* q_cls = q_creator.create();
  auto& dex = stores[0].get_dexen().front();
  for (auto* creator : {&g_creator, &x_creator, &y_creator, &p_creator}) {
    dex.push_back(creator->create());
  }
  dex.push_back(q_cls);

  run_virtual_merging();

  EXPECT_TRUE(q_cls->get_vmethods().empty());
}

TEST_F(VirtualMergingTest, Armv7HardLimitSkipsLateMerge) {
  auto scope = build_class_scope(stores);
  auto count_virtual_methods = [&]() {
    size_t count{0};
    for (const auto& [_, cls] : types) {
      count += cls->get_vmethods().size();
    }
    return count;
  };
  auto methods_before = count_virtual_methods();

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.armv7_hard_max_instruction_size = 100;
  inliner_config.set_architecture(Architecture::ARMV7);
  inliner_config.populate(scope);

  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles{},
         VirtualMerging::Strategy::kLexicographical,
         VirtualMerging::InsertionStrategy::kJumpTo);

  const auto& stats = vm.get_stats();
  EXPECT_GT(stats.removed_virtual_methods, 0);
  EXPECT_GT(stats.late_caller_too_large_methods, 0);
  EXPECT_EQ(stats.uninlinable_methods, 0);
  EXPECT_EQ(stats.caller_size_removed_methods, 0);
  EXPECT_EQ(methods_before - count_virtual_methods(),
            stats.removed_virtual_methods);
  EXPECT_EQ(stats.mergeable_pairs,
            stats.huge_methods + stats.uninlinable_methods +
                stats.caller_size_removed_methods +
                stats.late_caller_too_large_methods +
                stats.removed_virtual_methods);
}

TEST_F(VirtualMergingTest, MergedFooNoProfiles) {
  auto scope = build_class_scope(stores);

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  UnorderedMap<const DexMethodRef*, method_profiles::Stats> profile_data;
  auto make_call_count_stat = [](double call_count) {
    method_profiles::Stats stats{};
    stats.call_count = call_count;
    return stats;
  };
  // Normal order 3->2->1, reorder to 2->1->3.
  profile_data.emplace(get_method(23, "foo"), make_call_count_stat(100));
  profile_data.emplace(get_method(21, "foo"), make_call_count_stat(50));
  profile_data.emplace(get_method(1, "foo"), make_call_count_stat(100));

  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles::initialize(
             method_profiles::COLD_START, std::move(profile_data)),
         VirtualMerging::Strategy::kLexicographical,
         VirtualMerging::InsertionStrategy::kJumpTo);

  const auto* a_foo = get_method(0, "foo");
  ASSERT_NE(nullptr, a_foo);

  EXPECT_TRUE(instanceof_dominators(
      a_foo,
      {
          {get_type(3), get_type(2), get_type(1)}, // Head block.
          {get_type(13), get_type(12), get_type(11)}, // A1 sub-block
          {get_type(23), get_type(22), get_type(21)}, // A2 sub-block
          {get_type(33), get_type(32), get_type(31)}, // A3 sub-block
      }));
  EXPECT_TRUE(test_if_direction(a_foo, OPCODE_IF_NEZ));

  // Check that we got source blocks inserted correctly.
  {
    cfg::ScopedCFG cfg(const_cast<DexMethod*>(a_foo)->get_code());
    auto blocks = cfg->blocks();
    bool all = std::all_of(blocks.begin(), blocks.end(), [](auto* b) {
      return source_blocks::has_source_blocks(b);
    });
    EXPECT_TRUE(all) << show(*cfg);
  }
}

TEST_F(VirtualMergingTest, MergedBarNoProfiles) {
  auto scope = build_class_scope(stores);

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  UnorderedMap<const DexMethodRef*, method_profiles::Stats> profile_data;
  auto make_call_count_stat = [](double call_count) {
    method_profiles::Stats stats{};
    stats.call_count = call_count;
    return stats;
  };
  // Normal order 3->2->1, reorder to 2->1->3.
  profile_data.emplace(get_method(23, "foo"), make_call_count_stat(100));
  profile_data.emplace(get_method(21, "foo"), make_call_count_stat(50));
  profile_data.emplace(get_method(1, "foo"), make_call_count_stat(100));

  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles::initialize(
             method_profiles::COLD_START, std::move(profile_data)),
         VirtualMerging::Strategy::kLexicographical,
         VirtualMerging::InsertionStrategy::kJumpTo);

  const auto* a_bar = get_method(0, "bar");
  ASSERT_NE(nullptr, a_bar);

  EXPECT_TRUE(instanceof_dominators(
      a_bar,
      {
          {get_type(3), get_type(2), get_type(1)}, // Head block.
          {get_type(13), get_type(12), get_type(11)}, // A1 sub-block
          {get_type(23), get_type(22), get_type(21)}, // A2 sub-block
          {get_type(33), get_type(32), get_type(31)}, // A3 sub-block
      }));
}

TEST_F(VirtualMergingTest, MergedFooProfiles) {
  auto scope = build_class_scope(stores);

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  UnorderedMap<const DexMethodRef*, method_profiles::Stats> profile_data;
  auto make_call_count_stat = [](double call_count) {
    method_profiles::Stats stats{};
    stats.call_count = call_count;
    return stats;
  };
  // Normal order 3->2->1, reorder to 2->1->3.
  profile_data.emplace(get_method(23, "foo"), make_call_count_stat(100));
  profile_data.emplace(get_method(21, "foo"), make_call_count_stat(50));
  profile_data.emplace(get_method(1, "foo"), make_call_count_stat(100));

  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles::initialize(
             method_profiles::COLD_START, std::move(profile_data)),
         VirtualMerging::Strategy::kProfileCallCount,
         VirtualMerging::InsertionStrategy::kJumpTo);

  const auto* a_foo = get_method(0, "foo");
  ASSERT_NE(nullptr, a_foo);

  EXPECT_TRUE(instanceof_dominators(
      a_foo,
      {
          {get_type(2), get_type(1), get_type(3)}, // Head block.
          {get_type(13), get_type(12), get_type(11)}, // A1 sub-block
          {get_type(23), get_type(21), get_type(22)}, // A2 sub-block
          {get_type(33), get_type(32), get_type(31)}, // A3 sub-block
      }));
}

TEST_F(VirtualMergingTest, MergedBarFooProfiles) {
  auto scope = build_class_scope(stores);

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  UnorderedMap<const DexMethodRef*, method_profiles::Stats> profile_data;
  auto make_call_count_stat = [](double call_count) {
    method_profiles::Stats stats{};
    stats.call_count = call_count;
    return stats;
  };
  // Normal order 3->2->1, reorder to 2->1->3.
  profile_data.emplace(get_method(23, "foo"), make_call_count_stat(100));
  profile_data.emplace(get_method(21, "foo"), make_call_count_stat(50));
  profile_data.emplace(get_method(1, "foo"), make_call_count_stat(100));

  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles::initialize(
             method_profiles::COLD_START, std::move(profile_data)),
         VirtualMerging::Strategy::kProfileCallCount,
         VirtualMerging::InsertionStrategy::kJumpTo);

  const auto* a_bar = get_method(0, "bar");
  ASSERT_NE(nullptr, a_bar);

  EXPECT_TRUE(instanceof_dominators(
      a_bar,
      {
          {get_type(3), get_type(2), get_type(1)}, // Head block.
          {get_type(13), get_type(12), get_type(11)}, // A1 sub-block
          {get_type(23), get_type(22), get_type(21)}, // A2 sub-block
          {get_type(33), get_type(32), get_type(31)}, // A3 sub-block
      }));
}

TEST_F(VirtualMergingTest, MergedFooProfilesAppearBucketsAllAppear100) {
  auto scope = build_class_scope(stores);

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  UnorderedMap<const DexMethodRef*, method_profiles::Stats> profile_data;
  auto make_call_count_stat = [](double call_count, double appear100) {
    method_profiles::Stats stats{};
    stats.call_count = call_count;
    stats.appear_percent = appear100;
    return stats;
  };
  // Normal order 3->2->1, call-count 2->1->3, same appear..
  profile_data.emplace(get_method(23, "foo"), make_call_count_stat(100, 100));
  profile_data.emplace(get_method(21, "foo"), make_call_count_stat(50, 100));
  profile_data.emplace(get_method(1, "foo"), make_call_count_stat(100, 100));

  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles::initialize(
             method_profiles::COLD_START, std::move(profile_data)),
         VirtualMerging::Strategy::kProfileCallCount,
         VirtualMerging::InsertionStrategy::kJumpTo);

  const auto* a_foo = get_method(0, "foo");
  ASSERT_NE(nullptr, a_foo);

  EXPECT_TRUE(instanceof_dominators(
      a_foo,
      {
          {get_type(2), get_type(1), get_type(3)}, // Head block.
          {get_type(13), get_type(12), get_type(11)}, // A1 sub-block
          {get_type(23), get_type(21), get_type(22)}, // A2 sub-block
          {get_type(33), get_type(32), get_type(31)}, // A3 sub-block
      }));
}

TEST_F(VirtualMergingTest, MergedFooProfilesAppearBucketsDiffAppear100) {
  auto scope = build_class_scope(stores);

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  UnorderedMap<const DexMethodRef*, method_profiles::Stats> profile_data;
  auto make_call_count_stat = [](double call_count, double appear100) {
    method_profiles::Stats stats{};
    stats.call_count = call_count;
    stats.appear_percent = appear100;
    return stats;
  };
  // Normal order 3->2->1, call-count 2->1->3, but with appear now 1->2->3.
  profile_data.emplace(get_method(23, "foo"), make_call_count_stat(90, 80));
  profile_data.emplace(get_method(22, "foo"), make_call_count_stat(100, 80));
  profile_data.emplace(get_method(21, "foo"), make_call_count_stat(50, 100));
  profile_data.emplace(get_method(1, "foo"), make_call_count_stat(90, 90));

  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles::initialize(
             method_profiles::COLD_START, std::move(profile_data)),
         VirtualMerging::Strategy::kProfileAppearBucketsAndCallCount,
         VirtualMerging::InsertionStrategy::kJumpTo);

  const auto* a_foo = get_method(0, "foo");
  ASSERT_NE(nullptr, a_foo);

  EXPECT_TRUE(instanceof_dominators(
      a_foo,
      {
          {get_type(2), get_type(1), get_type(3)}, // Head block.
          {get_type(13), get_type(12), get_type(11)}, // A1 sub-block
          {get_type(21), get_type(22), get_type(23)}, // A2 sub-block
          {get_type(33), get_type(32), get_type(31)}, // A3 sub-block
      }));
}

TEST_F(VirtualMergingTest, MergedFooNoProfilesFallthrough) {
  auto scope = build_class_scope(stores);

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  UnorderedMap<const DexMethodRef*, method_profiles::Stats> profile_data;
  auto make_call_count_stat = [](double call_count) {
    method_profiles::Stats stats{};
    stats.call_count = call_count;
    return stats;
  };
  // Normal order 3->2->1, reorder to 2->1->3.
  profile_data.emplace(get_method(23, "foo"), make_call_count_stat(100));
  profile_data.emplace(get_method(21, "foo"), make_call_count_stat(50));
  profile_data.emplace(get_method(1, "foo"), make_call_count_stat(100));

  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles::initialize(
             method_profiles::COLD_START, std::move(profile_data)),
         VirtualMerging::Strategy::kLexicographical,
         VirtualMerging::InsertionStrategy::kFallthrough);

  const auto* a_foo = get_method(0, "foo");
  ASSERT_NE(nullptr, a_foo);

  EXPECT_TRUE(instanceof_dominators(
      a_foo,
      {
          {get_type(3), get_type(2), get_type(1)}, // Head block.
          {get_type(13), get_type(12), get_type(11)}, // A1 sub-block
          {get_type(23), get_type(22), get_type(21)}, // A2 sub-block
          {get_type(33), get_type(32), get_type(31)}, // A3 sub-block
      }));
  EXPECT_TRUE(test_if_direction(a_foo, OPCODE_IF_EQZ));
}

TEST_F(VirtualMergingTest, PerfConfig) {
  auto scope = build_class_scope(stores);

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  UnorderedMap<const DexMethodRef*, method_profiles::Stats> profile_data;
  auto make_call_count_stat = [](double appear100, double call_count) {
    method_profiles::Stats stats{};
    stats.appear_percent = appear100;
    stats.call_count = call_count;
    return stats;
  };

  //                          LA;
  //        LA1;              LA2;               LA3;
  // LA11; LA12; LA13;  LA21; LA22; LA23;  LA31; LA32; LA33;
  //
  // Block LA12 & LA2.

  profile_data.emplace(get_method(12, "foo"), make_call_count_stat(100, 100));
  profile_data.emplace(get_method(2, "foo"), make_call_count_stat(95, 100));
  profile_data.emplace(get_method(1, "foo"), make_call_count_stat(89, 100));

  VirtualMerging::PerfConfig pc{90, 1};

  VirtualMerging vm{stores, conf, inliner_config, 100, nullptr, pc};
  vm.run(method_profiles::MethodProfiles::initialize(
             method_profiles::COLD_START, std::move(profile_data)),
         VirtualMerging::Strategy::kProfileCallCount,
         VirtualMerging::InsertionStrategy::kJumpTo);

  EXPECT_NE(get_method(0, "foo"), nullptr);

  EXPECT_EQ(get_method(1, "foo"), nullptr);
  EXPECT_NE(get_method(2, "foo"), nullptr);
  EXPECT_EQ(get_method(3, "foo"), nullptr);

  EXPECT_EQ(get_method(11, "foo"), nullptr);
  EXPECT_NE(get_method(12, "foo"), nullptr);
  EXPECT_EQ(get_method(13, "foo"), nullptr);

  EXPECT_NE(get_method(21, "foo"), nullptr);
  EXPECT_NE(get_method(22, "foo"), nullptr);
  EXPECT_NE(get_method(23, "foo"), nullptr);

  EXPECT_EQ(get_method(31, "foo"), nullptr);
  EXPECT_EQ(get_method(32, "foo"), nullptr);
  EXPECT_EQ(get_method(33, "foo"), nullptr);
}

// Regression: merging source blocks during a virtual-merge split must combine
// `appear100` with `appear100` (a percentage, always <= 100), never with the
// `val` field. The fixture pins each block's SB val == idx (up to 33) but its
// appear100 == idx/100 (at most 0.33); a correct merge therefore keeps every
// resulting appear100 well under 1.0, whereas the old typo
// (`max(appear100, first_val->val)`) would push it up to a val magnitude.
TEST_F(VirtualMergingTest, MergedFooAppear100NotPollutedByVal) {
  auto scope = build_class_scope(stores);

  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  UnorderedMap<const DexMethodRef*, method_profiles::Stats> profile_data;
  auto make_call_count_stat = [](double call_count) {
    method_profiles::Stats stats{};
    stats.call_count = call_count;
    return stats;
  };
  profile_data.emplace(get_method(23, "foo"), make_call_count_stat(100));
  profile_data.emplace(get_method(21, "foo"), make_call_count_stat(50));
  profile_data.emplace(get_method(1, "foo"), make_call_count_stat(100));

  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles::initialize(
             method_profiles::COLD_START, std::move(profile_data)),
         VirtualMerging::Strategy::kLexicographical,
         VirtualMerging::InsertionStrategy::kJumpTo);

  const auto* a_foo = get_method(0, "foo");
  ASSERT_NE(nullptr, a_foo);
  ASSERT_NE(nullptr, a_foo->get_code());

  cfg::ScopedCFG cfg(const_cast<DexMethod*>(a_foo)->get_code());
  for (auto* block : cfg->blocks()) {
    source_blocks::foreach_source_block(block, [&block](const SourceBlock* sb) {
      auto appear100 = sb->get_appear100(0);
      if (appear100) {
        EXPECT_LE(*appear100, 1.0f)
            << "appear100 polluted by val in block " << block->id();
      }
    });
  }
}

TEST_F(VirtualMergingTest, ColdOverrideDoesNotCreateHotDispatchArm) {
  stores[0].get_dexen() = {
      {const_cast<DexClass*>(types.at(0)), const_cast<DexClass*>(types.at(1))}};
  for (size_t idx : {0, 1}) {
    auto* method = const_cast<DexMethod*>(get_method(idx, "foo"));
    source_blocks::foreach_source_block(
        method->get_code()->cfg().entry_block(),
        [](auto* sb) { sb->fill(SourceBlock::Val(0, 0)); });
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  VirtualMerging vm{stores, conf, inliner_config, 100};
  vm.run(method_profiles::MethodProfiles{},
         VirtualMerging::Strategy::kLexicographical,
         VirtualMerging::InsertionStrategy::kJumpTo);

  EXPECT_EQ(nullptr, get_method(1, "foo"));
  const auto& cfg = get_method(0, "foo")->get_code()->cfg();
  ASSERT_GT(cfg.num_blocks(), 1);
  for (auto* block : cfg.blocks()) {
    source_blocks::foreach_source_block(block, [&](auto* sb) {
      EXPECT_EQ(0, sb->get_val(0).value_or(-1)) << show(cfg);
    });
  }
}

class VirtualMergingProfilesTest
    : public VirtualMergingTest,
      public testing::WithParamInterface<
          std::tuple<bool, VirtualMerging::InsertionStrategy>> {
 protected:
  void set_profiles(size_t idx, const std::vector<SourceBlock::Val>& vals) {
    for (auto* method : types.at(idx)->get_vmethods()) {
      auto* entry = method->get_code()->cfg().entry_block();
      for (auto& mie : *entry) {
        if (mie.type == MFLOW_SOURCE_BLOCK) {
          mie.src_block =
              std::make_unique<SourceBlock>(mie.src_block->src, 0, vals);
        }
      }
    }
  }

  void merge() {
    auto [count_integrity, strategy] = GetParam();
    // As redex-all does: `disable_violation_fixes` clears count integrity.
    g_redex->preserve_count_integrity =
        count_integrity && !g_redex->disable_violation_fixes;
    g_redex->set_sb_interaction_index(
        {{"Cold", 0}, {"Hot", 1}, {"Unknown", 2}});
    auto scope = build_class_scope(stores);
    api::LevelChecker::init(19, scope);
    inliner::InlinerConfig inliner_config;
    inliner_config.populate(scope);
    // As VirtualMergingPass does: it inlines at the top level, outside any
    // try region.
    inliner_config.respect_sketchy_methods = false;
    // As the apps' configs do.
    inliner_config.throws_inline = true;
    VirtualMerging vm{stores, conf, inliner_config, 100};
    vm.run(method_profiles::MethodProfiles{},
           VirtualMerging::Strategy::kLexicographical, strategy);
  }

  // Merges `LAbstractHostSub;.foo`, whose entry values are 0, 5 and unknown
  // in the three interactions, into the abstract `LAbstractHost;.foo` and
  // returns the host's entry source block.
  const SourceBlock* merge_into_abstract_host() {
    auto* host_type = DexType::make_type("LAbstractHost;");
    ClassCreator host_creator(host_type);
    host_creator.set_access(ACC_PUBLIC | ACC_ABSTRACT);
    host_creator.set_super(type::java_lang_Object());
    auto* host_foo =
        DexMethod::make_method("LAbstractHost;.foo:()I")
            ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
    host_creator.add_method(host_foo);
    auto* host = host_creator.create();

    ClassCreator sub_creator(DexType::make_type("LAbstractHostSub;"));
    sub_creator.set_super(host_type);
    auto* sub_foo = assembler::method_from_string(R"(
      (method (public) "LAbstractHostSub;.foo:()I"
        (
          (load-param-object v1)
          (.src_block "LAbstractHostSub;.foo:()I" 0 (0 8) (5 25) ())
          (const v0 7)
          (return v0)
        )
      ))");
    sub_foo->get_code()->build_cfg();
    sub_creator.add_method(sub_foo);
    auto* sub = sub_creator.create();
    stores[0].get_dexen() = {{host, sub}};
    merge();

    EXPECT_FALSE(is_abstract(host_foo));
    if (host_foo->get_code() == nullptr) {
      ADD_FAILURE() << "LAbstractHost;.foo has no code";
      return nullptr;
    }
    return source_blocks::get_first_source_block(
        host_foo->get_code()->cfg().entry_block());
  }

  void expect_arm_values(const cfg::ControlFlowGraph& cfg,
                         const DexType* type,
                         const std::vector<SourceBlock::Val>& vals) {
    size_t arms = 0;
    for (auto* block : cfg.blocks()) {
      for (auto& mie : InstructionIterable(block)) {
        if (mie.insn->opcode() != OPCODE_CHECK_CAST ||
            mie.insn->get_type() != type) {
          continue;
        }
        ++arms;
        auto* sb = source_blocks::get_first_source_block(block);
        ASSERT_NE(nullptr, sb);
        ASSERT_EQ(vals.size(), sb->vals_size);
        for (size_t i = 0; i < vals.size(); ++i) {
          EXPECT_EQ(vals[i], sb->get_at(i)) << show(cfg);
        }
      }
    }
    EXPECT_EQ(1, arms);
  }

  // Merges `LReturnHostSub;.foo`, with the given body, into
  // `LReturnHost;.foo`, which returns 0, and returns the source block of the
  // return that VirtualMerging adds after the inlined override: the only
  // return block of the host whose source block is synthetic.
  const SourceBlock* merge_and_get_synthesized_return_sb(
      const std::string& sub_foo_body) {
    auto* host_type = DexType::make_type("LReturnHost;");
    ClassCreator host_creator(host_type);
    host_creator.set_super(type::java_lang_Object());
    auto* host_foo = assembler::method_from_string(R"(
      (method (public) "LReturnHost;.foo:()I"
        (
          (load-param-object v1)
          (.src_block "LReturnHost;.foo:()I" 0 (0 0) (0 0) ())
          (const v0 0)
          (return v0)
        )
      ))");
    host_foo->get_code()->build_cfg();
    host_creator.add_method(host_foo);
    auto* host = host_creator.create();

    // As in an app, `IllegalStateException` comes from the SDK.
    ClassCreator ise_creator(
        DexType::make_type("Ljava/lang/IllegalStateException;"));
    ise_creator.set_super(DexType::make_type("Ljava/lang/RuntimeException;"));
    ise_creator.set_access(ACC_PUBLIC);
    ise_creator.set_external();
    auto* ise_init = dynamic_cast<DexMethod*>(
        DexMethod::make_method("Ljava/lang/IllegalStateException;.<init>:()V"));
    ise_init->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
    ise_init->set_virtual(false);
    ise_init->set_external();
    ise_creator.add_method(ise_init);
    ise_creator.create();

    ClassCreator sub_creator(DexType::make_type("LReturnHostSub;"));
    sub_creator.set_super(host_type);
    sub_creator.add_field(DexField::make_field("LReturnHostSub;.flag:Z")
                              ->make_concrete(ACC_PUBLIC));
    auto* sub_foo = assembler::method_from_string(
        R"((method (public) "LReturnHostSub;.foo:()I" )" + sub_foo_body + ")");
    sub_foo->get_code()->build_cfg();
    sub_creator.add_method(sub_foo);
    auto* sub = sub_creator.create();
    stores[0].get_dexen() = {{host, sub}};
    merge();

    EXPECT_TRUE(sub->get_vmethods().empty());
    const auto& cfg = host_foo->get_code()->cfg();
    const SourceBlock* result = nullptr;
    for (auto* block : cfg.return_blocks()) {
      const auto* sb = source_blocks::get_first_source_block(block);
      if (sb != nullptr && sb->id == SourceBlock::kSyntheticId) {
        EXPECT_EQ(nullptr, result) << show(cfg);
        result = sb;
      }
    }
    EXPECT_NE(nullptr, result) << show(cfg);
    return result;
  }
};

TEST_P(VirtualMergingProfilesTest, DispatchArmKeepsEveryInteraction) {
  bool count_integrity = std::get<0>(GetParam());
  stores[0].get_dexen() = {
      {const_cast<DexClass*>(types.at(0)), const_cast<DexClass*>(types.at(1))}};
  const std::vector<SourceBlock::Val> callee_values{
      SourceBlock::Val(0, 8), SourceBlock::Val(count_integrity ? 37 : 1, 25),
      SourceBlock::Val::none()};
  auto host_values = callee_values;
  host_values[1] = SourceBlock::Val(0, 0);
  set_profiles(0, host_values);
  set_profiles(1, callee_values);
  merge();

  EXPECT_EQ(nullptr, get_method(1, "foo"));
  expect_arm_values(get_method(0, "foo")->get_code()->cfg(), get_type(1),
                    callee_values);
}

// An abstract host gets the first override's body as its own, so that
// override's entry values, the unknown one included, become the host's entry
// values.
TEST_P(VirtualMergingProfilesTest, AbstractHostEntryTakesFirstOverride) {
  const auto* sb = merge_into_abstract_host();
  ASSERT_NE(nullptr, sb);
  ASSERT_EQ(3u, sb->vals_size);
  EXPECT_EQ(SourceBlock::Val(0, 8), sb->get_at(0));
  EXPECT_EQ(SourceBlock::Val(5, 25), sb->get_at(1));
  EXPECT_EQ(SourceBlock::Val::none(), sb->get_at(2));
}

// With `disable_violation_fixes` set, a synthetic 0 stays in front of the
// arm's literal `1`, as before the fix; chaining keeps the two apart.
TEST_P(VirtualMergingProfilesTest, AbstractHostEntryWithDisableViolationFixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  const auto* sb = merge_into_abstract_host();
  ASSERT_NE(nullptr, sb);
  ASSERT_NE(nullptr, sb->next);
  ASSERT_EQ(3u, sb->vals_size);
  ASSERT_EQ(3u, sb->next->vals_size);
  for (size_t i = 0; i < 3; ++i) {
    EXPECT_EQ(SourceBlock::Val(0, 0), sb->get_at(i));
    EXPECT_EQ(SourceBlock::Val(1, 0), sb->next->get_at(i));
  }
}

// With `disable_violation_fixes` set, every arm gets the literal `1`, as
// before the fix.
TEST_P(VirtualMergingProfilesTest, DispatchArmWithDisableViolationFixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  stores[0].get_dexen() = {
      {const_cast<DexClass*>(types.at(0)), const_cast<DexClass*>(types.at(1))}};
  const std::vector<SourceBlock::Val> cold_values(3, SourceBlock::Val(0, 0));
  set_profiles(0, cold_values);
  set_profiles(1, cold_values);
  merge();

  EXPECT_EQ(nullptr, get_method(1, "foo"));
  expect_arm_values(get_method(0, "foo")->get_code()->cfg(), get_type(1),
                    std::vector<SourceBlock::Val>(3, SourceBlock::Val(1, 0)));
}

TEST_P(VirtualMergingProfilesTest, NestedArmUsesMergedChildEntry) {
  bool count_integrity = std::get<0>(GetParam());
  stores[0].get_dexen() = {{const_cast<DexClass*>(types.at(0)),
                            const_cast<DexClass*>(types.at(1)),
                            const_cast<DexClass*>(types.at(11))}};
  const std::vector<SourceBlock::Val> child_values{
      SourceBlock::Val(0, 8), SourceBlock::Val(count_integrity ? 5 : 0, 25),
      SourceBlock::Val::none()};
  const std::vector<SourceBlock::Val> leaf_values{
      SourceBlock::Val(0, 8), SourceBlock::Val(count_integrity ? 37 : 1, 75),
      SourceBlock::Val::none()};
  set_profiles(0, {SourceBlock::Val(0, 0), SourceBlock::Val(0, 0),
                   SourceBlock::Val::none()});
  set_profiles(1, child_values);
  set_profiles(11, leaf_values);
  merge();

  EXPECT_EQ(nullptr, get_method(1, "foo"));
  EXPECT_EQ(nullptr, get_method(11, "foo"));
  const auto& cfg = get_method(0, "foo")->get_code()->cfg();
  auto merged_values = leaf_values;
  merged_values[1] = SourceBlock::Val(count_integrity ? 42 : 1, 75);
  expect_arm_values(cfg, get_type(1), merged_values);
  expect_arm_values(cfg, get_type(11), leaf_values);
}

TEST_P(VirtualMergingProfilesTest, MissingEntryKeepsExistingFallback) {
  stores[0].get_dexen() = {{const_cast<DexClass*>(types.at(0)),
                            const_cast<DexClass*>(types.at(1)),
                            const_cast<DexClass*>(types.at(2))}};
  const std::vector<SourceBlock::Val> cold_values(3, SourceBlock::Val(0, 0));
  set_profiles(0, cold_values);
  set_profiles(2, cold_values);
  for (auto* method : types.at(1)->get_vmethods()) {
    auto* entry = method->get_code()->cfg().entry_block();
    for (auto it = entry->begin(); it != entry->end();) {
      if (it->type == MFLOW_SOURCE_BLOCK) {
        it = entry->remove_mie(it);
      } else {
        ++it;
      }
    }
  }
  merge();

  EXPECT_EQ(nullptr, get_method(1, "foo"));
  EXPECT_EQ(nullptr, get_method(2, "foo"));
  const auto& cfg = get_method(0, "foo")->get_code()->cfg();
  expect_arm_values(cfg, get_type(1),
                    std::vector<SourceBlock::Val>(3, SourceBlock::Val(1, 0)));
  expect_arm_values(cfg, get_type(2), cold_values);
}

// The return added after the inlined override runs once for each normal
// return of the override, not once per call: calls that end in a throw never
// reach it. The override is
//   int foo() { if (flag) throw new IllegalStateException(); return 1; }
// Interaction 0 returns on some calls and throws on others, interaction 1
// always throws, and interaction 2 has no profile.
TEST_P(VirtualMergingProfilesTest, SynthesizedReturnTakesTheOverridesReturns) {
  bool count_integrity = std::get<0>(GetParam());
  auto val = [&](float count, float appear100) {
    return std::to_string(count_integrity ? count : 1) + " " +
           std::to_string(appear100);
  };
  const auto* sb = merge_and_get_synthesized_return_sb(
      R"((
        (load-param-object v2)
        (.src_block "LReturnHostSub;.foo:()I" 0 ()" +
      val(10, 50) + ") (" + val(10, 100) + R"() ())
        (iget-boolean v2 "LReturnHostSub;.flag:Z")
        (move-result-pseudo v0)
        (if-eqz v0 :ret)
        (.src_block "LReturnHostSub;.foo:()I" 1 ()" +
      val(7, 30) + ") (" + val(10, 100) + R"() ())
        (new-instance "Ljava/lang/IllegalStateException;")
        (move-result-pseudo-object v1)
        (invoke-direct (v1) "Ljava/lang/IllegalStateException;.<init>:()V")
        (throw v1)
        (:ret)
        (.src_block "LReturnHostSub;.foo:()I" 2 ()" +
      val(3, 40) + R"() (0 0) ())
        (const v0 1)
        (return v0)
      ))");
  ASSERT_NE(nullptr, sb);
  ASSERT_EQ(3u, sb->vals_size);
  EXPECT_EQ(SourceBlock::Val(count_integrity ? 3 : 1, 40), sb->get_at(0))
      << sb->show();
  EXPECT_EQ(SourceBlock::Val(0, 0), sb->get_at(1)) << sb->show();
  EXPECT_EQ(SourceBlock::Val::none(), sb->get_at(2)) << sb->show();
}

// Each normal return of the override reaches the return added after it, so
// that return combines the override's return blocks: counts add up, coverage
// takes the largest, and appear100 takes the largest. The override is
//   int foo() { if (flag) return 1; return 2; }
TEST_P(VirtualMergingProfilesTest,
       SynthesizedReturnCombinesTheOverridesReturns) {
  bool count_integrity = std::get<0>(GetParam());
  auto val = [&](float count, float appear100) {
    return std::to_string(count_integrity ? count : 1) + " " +
           std::to_string(appear100);
  };
  const auto* sb = merge_and_get_synthesized_return_sb(
      R"((
        (load-param-object v2)
        (.src_block "LReturnHostSub;.foo:()I" 0 ()" +
      val(10, 100) + R"() (0 0) ())
        (iget-boolean v2 "LReturnHostSub;.flag:Z")
        (move-result-pseudo v0)
        (if-eqz v0 :second)
        (.src_block "LReturnHostSub;.foo:()I" 1 ()" +
      val(3, 40) + R"() (0 0) ())
        (const v0 1)
        (return v0)
        (:second)
        (.src_block "LReturnHostSub;.foo:()I" 2 ()" +
      val(7, 60) + R"() (0 0) ())
        (const v0 2)
        (return v0)
      ))");
  ASSERT_NE(nullptr, sb);
  ASSERT_EQ(3u, sb->vals_size);
  EXPECT_EQ(SourceBlock::Val(count_integrity ? 10 : 1, 60), sb->get_at(0))
      << sb->show();
  EXPECT_EQ(SourceBlock::Val(0, 0), sb->get_at(1)) << sb->show();
  EXPECT_EQ(SourceBlock::Val::none(), sb->get_at(2)) << sb->show();
}

// An override that always throws, like
//   int foo() { throw new IllegalStateException(); }
// never reaches the return added after it.
TEST_P(VirtualMergingProfilesTest,
       SynthesizedReturnOfThrowingOverrideNeverRuns) {
  bool count_integrity = std::get<0>(GetParam());
  const std::string val = std::to_string(count_integrity ? 10 : 1) + " 100";
  const auto* sb = merge_and_get_synthesized_return_sb(
      R"((
        (load-param-object v2)
        (.src_block "LReturnHostSub;.foo:()I" 0 ()" +
      val + ") (" + val + R"() ())
        (new-instance "Ljava/lang/IllegalStateException;")
        (move-result-pseudo-object v1)
        (invoke-direct (v1) "Ljava/lang/IllegalStateException;.<init>:()V")
        (throw v1)
      ))");
  ASSERT_NE(nullptr, sb);
  ASSERT_EQ(3u, sb->vals_size);
  for (size_t i = 0; i < 3; ++i) {
    EXPECT_EQ(SourceBlock::Val(0, 0), sb->get_at(i)) << sb->show();
  }
}

// With `disable_violation_fixes` set, the return copies the override's entry
// values.
TEST_P(VirtualMergingProfilesTest, SynthesizedReturnWithDisableViolationFixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  const auto* sb = merge_and_get_synthesized_return_sb(R"((
    (load-param-object v2)
    (.src_block "LReturnHostSub;.foo:()I" 0 (1 100) (1 100) ())
    (new-instance "Ljava/lang/IllegalStateException;")
    (move-result-pseudo-object v1)
    (invoke-direct (v1) "Ljava/lang/IllegalStateException;.<init>:()V")
    (throw v1)
  ))");
  ASSERT_NE(nullptr, sb);
  ASSERT_EQ(3u, sb->vals_size);
  EXPECT_EQ(SourceBlock::Val(1, 100), sb->get_at(0)) << sb->show();
  EXPECT_EQ(SourceBlock::Val(1, 100), sb->get_at(1)) << sb->show();
  EXPECT_EQ(SourceBlock::Val::none(), sb->get_at(2)) << sb->show();
}

INSTANTIATE_TEST_SUITE_P(
    Modes,
    VirtualMergingProfilesTest,
    testing::Combine(
        testing::Bool(),
        testing::Values(VirtualMerging::InsertionStrategy::kJumpTo,
                        VirtualMerging::InsertionStrategy::kFallthrough)));
