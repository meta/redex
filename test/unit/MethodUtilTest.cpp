/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "MethodUtil.h"

#include "CppUtil.h"
#include "Creators.h"
#include "DexAnnotation.h"
#include "DexMethodHandle.h"
#include "DexUtil.h"
#include "EnumUtilsHolders.h"
#include "IRAssembler.h"
#include "InitClassesWithSideEffects.h"
#include "ProguardConfiguration.h"
#include "Purity.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "Show.h"
#include "TypeUtil.h"

class MethodUtilTest : public RedexTest {};

namespace {

// Makes the class `name` with superclass `super` and the methods `methods`.
DexClass* make_class_with_methods(const char* name,
                                  DexType* super,
                                  const std::vector<const char*>& methods) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(super);
  for (const auto* method : methods) {
    creator.add_method(assembler::method_from_string(method));
  }
  return creator.create();
}

// Attaches to `cls` an annotation whose value is `method_handle`.
void annotate_with_method_handle(DexClass* cls,
                                 DexMethodHandle* method_handle) {
  auto annotation = std::make_unique<DexAnnotation>(
      DexType::make_type("LAnno;"), DAV_RUNTIME);
  annotation->add_element(
      "value", std::make_unique<DexEncodedValueMethodHandle>(method_handle));
  auto annotation_set = std::make_unique<DexAnnotationSet>();
  annotation_set->add_annotation(std::move(annotation));
  always_assert(cls->attach_annotation_set(std::move(annotation_set)));
}

const DexMethod* method_def(const char* method) {
  return DexMethod::get_method(method)->as_def();
}

const DexClass* class_def(const char* type) {
  return type_class(DexType::get_type(type));
}

} // namespace

TEST_F(MethodUtilTest, test_count_opcodes) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (const v6 6)
    )
  )");

  EXPECT_EQ(6, method::count_opcode_of_types(code.get(), {OPCODE_CONST}));
  code->build_cfg();
  EXPECT_EQ(6, method::count_opcode_of_types(code->cfg(), {OPCODE_CONST}));
  EXPECT_EQ(
      6,
      method::count_opcode_of_types(code->cfg().entry_block(), {OPCODE_CONST}));
  code->clear_cfg();
}

TEST_F(MethodUtilTest, can_change_signature) {
  auto make = [](const char* signature, DexAccessFlags access) {
    return DexMethod::make_method(signature)->make_concrete(access, false);
  };
  auto* plain = make("LA;.plain:()V", ACC_PUBLIC | ACC_STATIC);
  EXPECT_TRUE(method::can_change_signature(plain));

  auto* kept = make("LA;.kept:()V", ACC_PUBLIC | ACC_STATIC);
  kept->rstate.set_root();
  EXPECT_FALSE(method::can_change_signature(kept));

  // `-keep,allowobfuscation`: the method may be renamed, but it is kept.
  auto* kept_obfuscatable =
      make("LA;.keptObfuscatable:()V", ACC_PUBLIC | ACC_STATIC);
  keep_rules::impl::KeepState::set_has_keep(kept_obfuscatable,
                                            keep_reason::UNKNOWN);
  keep_rules::impl::KeepState::set_allowobfuscation(kept_obfuscatable);
  ASSERT_TRUE(can_rename(kept_obfuscatable));
  EXPECT_FALSE(method::can_change_signature(kept_obfuscatable));

  auto* native = make("LA;.jni:()V", ACC_PUBLIC | ACC_STATIC | ACC_NATIVE);
  EXPECT_FALSE(method::can_change_signature(native));

  auto* no_optimizations = make("LA;.noOpt:()V", ACC_PUBLIC | ACC_STATIC);
  no_optimizations->rstate.set_no_optimizations();
  EXPECT_FALSE(method::can_change_signature(no_optimizations));

  // The runtime implements the methods of an annotation interface itself.
  auto* value = DexMethod::make_method("LTag;.value:()I")
                    ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                    /* is_virtual */ true);
  ClassCreator tag_creator(DexType::make_type("LTag;"));
  tag_creator.set_super(type::java_lang_Object());
  tag_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT |
                         ACC_ANNOTATION);
  tag_creator.add_method(value);
  tag_creator.create();
  EXPECT_FALSE(method::can_change_signature(value));
}

TEST_F(MethodUtilTest, keep_allows_changes) {
  auto make = [](const char* signature) {
    return DexField::make_field(signature)->make_concrete(ACC_PUBLIC);
  };
  auto* plain = make("LA;.plain:I");
  EXPECT_TRUE(keep_allows_changes(plain));

  // `-keep`: neither deleting nor renaming.
  auto* kept = make("LA;.kept:I");
  kept->rstate.set_root();
  EXPECT_FALSE(keep_allows_changes(kept));

  // `-keep,allowobfuscation`: renaming, but no deleting.
  auto* obfuscatable = make("LA;.obfuscatable:I");
  keep_rules::impl::KeepState::set_has_keep(obfuscatable, keep_reason::UNKNOWN);
  keep_rules::impl::KeepState::set_allowobfuscation(obfuscatable);
  ASSERT_TRUE(can_rename(obfuscatable));
  ASSERT_FALSE(can_delete(obfuscatable));
  EXPECT_FALSE(keep_allows_changes(obfuscatable));

  // `-keepnames`: deleting, but no renaming.
  auto* keepnames = make("LA;.keepnames:I");
  keepnames->rstate.set_keepnames();
  ASSERT_TRUE(can_delete(keepnames));
  ASSERT_FALSE(can_rename(keepnames));
  EXPECT_FALSE(keep_allows_changes(keepnames));

  // `-keep,allowshrinking,allowobfuscation`: deleting and renaming.
  auto* shrinkable = make("LA;.shrinkable:I");
  keep_rules::impl::KeepState::set_has_keep(shrinkable, keep_reason::UNKNOWN);
  keep_rules::impl::KeepState::set_allowshrinking(shrinkable);
  keep_rules::impl::KeepState::set_allowobfuscation(shrinkable);
  EXPECT_TRUE(keep_allows_changes(shrinkable));

  // `can_change_signature` builds on it.
  auto* keepnames_method = DexMethod::make_method("LA;.keepnames:()V")
                               ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  keepnames_method->rstate.set_keepnames();
  EXPECT_FALSE(keep_allows_changes(keepnames_method));
  EXPECT_FALSE(method::can_change_signature(keepnames_method));
}

// A static initializer that makes a method handle call or a call through a call
// site may run any code, so it may have side effects.
TEST_F(MethodUtilTest, clinitWithDynamicInvokeMayHaveSideEffects) {
  auto make_class = [](const char* name, const std::string& body) {
    auto* clinit = assembler::method_from_string(
        std::string(R"((method (public static constructor) ")") + name +
        R"(.<clinit>:()V" )" + body + ")");
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_method(clinit);
    return creator.create();
  };
  auto* polymorphic = make_class("LPolymorphic;", R"(
    (
      (const-method-handle invoke-static "LBar;.run:()V")
      (move-result-pseudo-object v0)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
      (return-void)
    )
  )");
  EXPECT_NE(method::clinit_may_have_side_effects(
                polymorphic, /* allow_benign_method_invocations */ false),
            nullptr);

  // The `invoke-static` becomes an `invoke-custom`.
  auto* custom = make_class("LCustom;", R"(
    (
      (invoke-static () "LCustom;.placeholder:()V")
      (return-void)
    )
  )");
  redex::make_invoke_custom(custom->get_clinit()->get_code(), "run", "()V");
  EXPECT_NE(method::clinit_may_have_side_effects(
                custom, /* allow_benign_method_invocations */ false),
            nullptr);
}

// `static final Byte B = 1;` boxes with `Byte.valueOf`, a pure method: it
// writes nothing, runs no app code and cannot be overridden, so the static
// initializer has no side effect. A call of a library method that is not pure,
// `System.gc()`, may have one.
TEST_F(MethodUtilTest, clinitCallingOnlyPureMethodsHasNoSideEffects) {
  auto make_class = [](const char* name, const std::string& body) {
    auto* clinit = assembler::method_from_string(
        std::string(R"((method (public static constructor) ")") + name +
        R"(.<clinit>:()V" )" + body + ")");
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_field(
        DexField::make_field(std::string(name) + ".B:Ljava/lang/Byte;")
            ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL));
    creator.add_method(clinit);
    return creator.create();
  };
  auto* pure = make_class("LPure;", R"(
    (
      (const v0 1)
      (invoke-static (v0) "Ljava/lang/Byte;.valueOf:(B)Ljava/lang/Byte;")
      (move-result-object v0)
      (sput-object v0 "LPure;.B:Ljava/lang/Byte;")
      (return-void)
    )
  )");
  auto* impure = make_class("LImpure;", R"(
    (
      (invoke-static () "Ljava/lang/System;.gc:()V")
      (return-void)
    )
  )");
  const auto pure_methods = get_pure_methods();
  ASSERT_EQ(pure_methods.count(DexMethod::get_method(
                "Ljava/lang/Byte;.valueOf:(B)Ljava/lang/Byte;")),
            1u);
  for (bool allow_benign : {false, true}) {
    EXPECT_EQ(method::clinit_may_have_side_effects(
                  pure, allow_benign, /* clinit_has_no_side_effects */ nullptr,
                  /* non_true_virtuals */ nullptr, &pure_methods),
              nullptr);
    EXPECT_EQ(method::clinit_may_have_side_effects(
                  impure, allow_benign,
                  /* clinit_has_no_side_effects */ nullptr,
                  /* non_true_virtuals */ nullptr, &pure_methods),
              impure);
  }
  // Without the pure methods, nothing is known about the call.
  EXPECT_EQ(method::clinit_may_have_side_effects(
                pure, /* allow_benign_method_invocations */ true),
            pure);

  // InitClassesWithSideEffects uses the pure methods: initializing `LPure;`
  // needs no init-class, initializing `LImpure;` does.
  Scope scope{pure, impure};
  init_classes::InitClassesWithSideEffects init_classes(
      scope, /* create_init_class_insns */ true);
  EXPECT_EQ(init_classes.refine(pure->get_type()), nullptr);
  EXPECT_EQ(init_classes.refine(impure->get_type()), impure->get_type());
}

// `static final String NAME = name(Mode.A);` with
// `static <E extends Enum<E>> String name(E e) { return e.toString(); }`
// inlined calls `Enum.toString`, which an enum or one of its constants may
// override with code that writes another class's field, so the call may have a
// side effect. `Enum.name` is final, so a call of it runs the pure library
// method. StaticReloPassV2 runs the analysis without the benign methods.
TEST_F(MethodUtilTest, clinitCallingOverridableEnumToStringMayHaveSideEffects) {
  auto make_class = [](const char* name, const char* callee) {
    auto* clinit = assembler::method_from_string(
        std::string(R"((method (public static constructor) ")") + name +
        R"(.<clinit>:()V"
          (
            (sget-object "LMode;.A:LMode;")
            (move-result-pseudo-object v0)
            (invoke-virtual (v0) ")" +
        callee + R"(")
            (return-void)
          )
        ))");
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_method(clinit);
    return creator.create();
  };
  auto* to_string = make_class(
      "LToString;", "Ljava/lang/Enum;.toString:()Ljava/lang/String;");
  auto* name =
      make_class("LName;", "Ljava/lang/Enum;.name:()Ljava/lang/String;");
  const method::ClInitHasNoSideEffectsPredicate mode_has_no_side_effects =
      [](const DexType* type) { return type == DexType::get_type("LMode;"); };
  const auto pure_methods = get_pure_methods();
  EXPECT_EQ(method::clinit_may_have_side_effects(
                to_string, /* allow_benign_method_invocations */ false,
                &mode_has_no_side_effects, /* non_true_virtuals */ nullptr,
                &pure_methods),
            to_string);
  EXPECT_EQ(method::clinit_may_have_side_effects(
                name, /* allow_benign_method_invocations */ false,
                &mode_has_no_side_effects, /* non_true_virtuals */ nullptr,
                &pure_methods),
            nullptr);
}

// The code of a method marked `no_optimizations` may differ from the code that
// runs: for example, another library may supply its class at run time. As
// Redex sees them, these static initializers have no side effects:
//
// class Table { static final int[] T = new int[4]; }
// class Factory {
//   static final int[] T = make();
//   static int[] make() { return new int[4]; }
// }
// class Single {
//   static final Single INSTANCE = new Single();
// }
//
// Each case marks one method `no_optimizations`: `Table.<clinit>` itself,
// `Factory.make()`, which `Factory.<clinit>` calls, or `Single.<init>`,
// which `Single.<clinit>` calls. Then the code that runs is unknown, so
// initializing the class may have side effects, and
// `InitClassesWithSideEffects` reports that the class still needs
// initializing.
TEST_F(MethodUtilTest, clinitRunningNoOptimizationsCodeMayHaveSideEffects) {
  auto make_class = [](const char* name, const char* field,
                       const std::vector<std::string>& methods) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_field(DexField::make_field(std::string(name) + field)
                          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL));
    for (const auto& method : methods) {
      creator.add_method(assembler::method_from_string(method));
    }
    return creator.create();
  };
  auto* table = make_class("LTable;", ".T:[I", {R"(
    (method (public static constructor) "LTable;.<clinit>:()V"
      (
        (const v0 4)
        (new-array v0 "[I")
        (move-result-pseudo-object v0)
        (sput-object v0 "LTable;.T:[I")
        (return-void)
      )
    )
  )"});
  auto* factory = make_class("LFactory;", ".T:[I",
                             {R"(
    (method (public static constructor) "LFactory;.<clinit>:()V"
      (
        (invoke-static () "LFactory;.make:()[I")
        (move-result-object v0)
        (sput-object v0 "LFactory;.T:[I")
        (return-void)
      )
    )
  )",
                              R"(
    (method (public static) "LFactory;.make:()[I"
      (
        (const v0 4)
        (new-array v0 "[I")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"});
  // The test supplies `Object.<init>` as Redex loads it from the Android
  // library: external, with no code. The analysis ignores a call of it only
  // when Redex has its definition. Without this definition, the analysis
  // would report that initializing `Single` may have side effects even
  // before the test marks `Single.<init>`.
  auto* object_init = dynamic_cast<DexMethod*>(
      DexMethod::make_method("Ljava/lang/Object;.<init>:()V"));
  object_init->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
  object_init->set_external();
  object_init->set_deobfuscated_name(show(object_init));
  auto* single = make_class("LSingle;", ".INSTANCE:LSingle;",
                            {R"(
    (method (public static constructor) "LSingle;.<clinit>:()V"
      (
        (new-instance "LSingle;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "LSingle;.<init>:()V")
        (sput-object v0 "LSingle;.INSTANCE:LSingle;")
        (return-void)
      )
    )
  )",
                             R"(
    (method (public constructor) "LSingle;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (return-void)
      )
    )
  )"});
  const std::vector<std::pair<const DexClass*, const char*>> cases = {
      {table, "LTable;.<clinit>:()V"},
      {factory, "LFactory;.make:()[I"},
      {single, "LSingle;.<init>:()V"},
  };
  const auto pure_methods = get_pure_methods();
  auto analyze = [&](const DexClass* cls) {
    return method::clinit_may_have_side_effects(
        cls, /* allow_benign_method_invocations */ true,
        /* clinit_has_no_side_effects */ nullptr,
        /* non_true_virtuals */ nullptr, &pure_methods);
  };
  for (const auto& [cls, _] : cases) {
    EXPECT_EQ(analyze(cls), nullptr) << show(cls);
  }

  for (const auto& [cls, method] : cases) {
    DexMethod::get_method(method)->as_def()->rstate.set_no_optimizations();
    EXPECT_EQ(analyze(cls), cls) << method;
  }
  Scope scope{table, factory, single};
  init_classes::InitClassesWithSideEffects init_classes(
      scope, /* create_init_class_insns */ true);
  for (const auto& [cls, method] : cases) {
    EXPECT_EQ(init_classes.refine(cls->get_type()), cls->get_type()) << method;
  }
}

// A method handle pins the method that it names wherever it is held: in code,
// as the bootstrap method and arguments of a call site, in a static field value
// or in an annotation. An invoke-instance handle that names a method by a
// subclass also pins the method that it resolves to. Calling each of these
// handles runs the method that it pins. The handles also pin the classes that
// they name, `LSub;` among them, which declares no method, and the classes of
// the methods that they resolve to.
TEST_F(MethodUtilTest, gather_method_handle_pins_methods_and_classes) {
  auto* base = make_class_with_methods("LBase;", type::java_lang_Object(), {R"(
    (method (public) "LBase;.run:()V" ((load-param-object v0) (return-void)))
  )"});
  auto* sub = make_class_with_methods("LSub;", base->get_type(), {});
  auto* boot = make_class_with_methods("LBoot;", type::java_lang_Object(), {R"(
    (method (public static) "LBoot;.bootstrap:(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;Ljava/lang/invoke/MethodHandle;)Ljava/lang/invoke/CallSite;"
     ((const v0 0) (return-object v0)))
  )"});
  auto* foo = make_class_with_methods("LFoo;", type::java_lang_Object(),
                                      {
                                          R"(
    (method (public static) "LFoo;.compute:(I)I" ((load-param v0) (return v0)))
  )",
                                          R"(
    (method (public static) "LFoo;.linked:()V" ((return-void)))
  )",
                                          R"(
    (method (public static) "LFoo;.stored:()V" ((return-void)))
  )",
                                          R"(
    (method (public static) "LFoo;.annotated:()V" ((return-void)))
  )",
                                          R"(
    (method (public static) "LFoo;.unnamed:()V" ((return-void)))
  )",
                                      });
  auto* user = make_class_with_methods("LUser;", type::java_lang_Object(), {R"(
    (method (public static) "LUser;.use:()V"
     (
      (const-method-handle invoke-static "LFoo;.compute:(I)I")
      (move-result-pseudo-object v0)
      (const-method-handle invoke-instance "LSub;.run:()V")
      (move-result-pseudo-object v0)
      (invoke-static () "LUser;.placeholder:()V")
      (return-void)
     )
    )
  )"});
  std::vector<std::unique_ptr<DexEncodedValue>> bootstrap_args;
  bootstrap_args.push_back(
      std::make_unique<DexEncodedValueMethodHandle>(redex::make_method_handle(
          METHOD_HANDLE_TYPE_INVOKE_STATIC, "LFoo;.linked:()V")));
  redex::make_invoke_custom(
      DexMethod::get_method("LUser;.use:()V")->as_def()->get_code(), "run",
      "()V", std::move(bootstrap_args));
  user->add_field(
      DexField::make_field("LUser;.HANDLE:Ljava/lang/invoke/MethodHandle;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::make_unique<DexEncodedValueMethodHandle>(
                  redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_STATIC,
                                            "LFoo;.stored:()V"))));
  annotate_with_method_handle(
      user,
      redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_STATIC,
                                "LFoo;.annotated:()V"));

  auto pins = method::gather_method_handle_pins({base, sub, boot, foo, user});

  const char* bootstrap =
      "LBoot;.bootstrap:(Ljava/lang/invoke/MethodHandles$Lookup;"
      "Ljava/lang/String;Ljava/lang/invoke/MethodType;"
      "Ljava/lang/invoke/MethodHandle;)Ljava/lang/invoke/CallSite;";
  for (const auto* method : {
           "LFoo;.compute:(I)I",
           "LBase;.run:()V",
           bootstrap,
           "LFoo;.linked:()V",
           "LFoo;.stored:()V",
           "LFoo;.annotated:()V",
       }) {
    EXPECT_TRUE(pins.contains(method_def(method))) << method;
    EXPECT_TRUE(pins.is_callee(method_def(method))) << method;
  }
  EXPECT_FALSE(pins.contains(method_def("LFoo;.unnamed:()V")));
  EXPECT_FALSE(pins.contains(method_def("LUser;.use:()V")));
  for (const auto* type : {"LBase;", "LSub;", "LBoot;", "LFoo;"}) {
    EXPECT_TRUE(pins.contains(class_def(type))) << type;
  }
  EXPECT_FALSE(pins.contains(class_def("LUser;")));
}

// An invoke-direct method handle of `LA;.m` in `LC;`, a subclass of `LB;`,
// which overrides `m`, names `LA;.m` and runs `LB;.m` on Android 9: it pins
// both, and only `LB;.m` is a callee. ART versions disagree on what it runs,
// so it resolves to no method, and of the classes only the one it names is
// pinned.
TEST_F(MethodUtilTest, gather_method_handle_pins_invoke_direct) {
  auto* a = make_class_with_methods("LA;", type::java_lang_Object(), {R"(
    (method (public) "LA;.m:()V" ((load-param-object v0) (return-void)))
  )"});
  auto* b = make_class_with_methods("LB;", a->get_type(), {R"(
    (method (public) "LB;.m:()V" ((load-param-object v0) (return-void)))
  )"});
  auto* c = make_class_with_methods("LC;", b->get_type(), {R"(
    (method (public static) "LC;.use:()V"
     (
      (const-method-handle invoke-direct "LA;.m:()V")
      (move-result-pseudo-object v0)
      (return-void)
     )
    )
  )"});

  auto pins = method::gather_method_handle_pins({a, b, c});

  EXPECT_TRUE(pins.contains(method_def("LA;.m:()V")));
  EXPECT_FALSE(pins.is_callee(method_def("LA;.m:()V")));
  EXPECT_TRUE(pins.contains(method_def("LB;.m:()V")));
  EXPECT_TRUE(pins.is_callee(method_def("LB;.m:()V")));
  EXPECT_FALSE(pins.contains(method_def("LC;.use:()V")));
  EXPECT_TRUE(pins.contains(a));
  EXPECT_FALSE(pins.contains(b));
  EXPECT_FALSE(pins.contains(c));
}

// class Base extends Missing {} // Missing is not in the input
// class Sub extends Base { public void m() {} }
// class Other { public void m() {} }
// class User { MethodHandle h = <invoke-instance handle of Base.m>; }
//
// The handle resolves to no method, so it pins the methods with its name and
// prototype that may run on a `Base`, and calling it may run them: `Sub.m()`,
// but not `Other.m()`.
TEST_F(MethodUtilTest, gather_method_handle_pins_unresolved) {
  create_object_class();
  auto* base =
      make_class_with_methods("LBase;", DexType::make_type("LMissing;"), {});
  auto* sub = make_class_with_methods("LSub;", base->get_type(), {R"(
    (method (public) "LSub;.m:()V" ((load-param-object v0) (return-void)))
  )"});
  auto* other =
      make_class_with_methods("LOther;", type::java_lang_Object(), {R"(
    (method (public) "LOther;.m:()V" ((load-param-object v0) (return-void)))
  )"});
  auto* user = make_class_with_methods("LUser;", type::java_lang_Object(), {R"(
    (method (public static) "LUser;.use:()V"
     (
      (const-method-handle invoke-instance "LBase;.m:()V")
      (move-result-pseudo-object v0)
      (return-void)
     )
    )
  )"});

  auto pins = method::gather_method_handle_pins({base, sub, other, user});

  EXPECT_TRUE(pins.contains(method_def("LSub;.m:()V")));
  EXPECT_TRUE(pins.is_callee(method_def("LSub;.m:()V")));
  EXPECT_FALSE(pins.contains(method_def("LOther;.m:()V")));
  EXPECT_FALSE(pins.is_callee(method_def("LOther;.m:()V")));
  EXPECT_TRUE(pins.contains(base));
  EXPECT_FALSE(pins.contains(sub));
}

// A field method handle pins its field wherever it is held: in code, in a
// static field value or in an annotation. A handle that names a field by a
// subclass pins the field that it resolves to, the class that it names and the
// class of that field.
TEST_F(MethodUtilTest, gather_method_handle_pins_fields) {
  ClassCreator base(DexType::make_type("LFields;"));
  base.set_super(type::java_lang_Object());
  for (const auto* field :
       {"LFields;.read:I", "LFields;.written:I", "LFields;.unnamed:I"}) {
    base.add_field(
        DexField::make_field(field)->make_concrete(ACC_PUBLIC | ACC_STATIC));
  }
  base.add_field(
      DexField::make_field("LFields;.annotated:I")->make_concrete(ACC_PUBLIC));
  auto* base_cls = base.create();
  ClassCreator sub(DexType::make_type("LSubFields;"));
  sub.set_super(base_cls->get_type());
  auto* sub_cls = sub.create();

  ClassCreator user(DexType::make_type("LFieldUser;"));
  user.set_super(type::java_lang_Object());
  user.add_method(assembler::method_from_string(R"(
    (method (public static) "LFieldUser;.use:()V"
     (
      (const-method-handle static-get "LSubFields;.read:I")
      (move-result-pseudo-object v0)
      (return-void)
     )
    )
  )"));
  user.add_field(
      DexField::make_field("LFieldUser;.HANDLE:Ljava/lang/invoke/MethodHandle;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::make_unique<DexEncodedValueMethodHandle>(
                  redex::make_method_handle(METHOD_HANDLE_TYPE_STATIC_PUT,
                                            "LFields;.written:I"))));
  auto* user_cls = user.create();
  annotate_with_method_handle(
      user_cls, redex::make_method_handle(METHOD_HANDLE_TYPE_INSTANCE_GET,
                                          "LFields;.annotated:I"));

  auto pins = method::gather_method_handle_pins({base_cls, sub_cls, user_cls});

  auto pinned = [&](const char* field) {
    return pins.contains(DexField::get_field(field)->as_def());
  };
  EXPECT_TRUE(pinned("LFields;.read:I"));
  EXPECT_TRUE(pinned("LFields;.written:I"));
  EXPECT_TRUE(pinned("LFields;.annotated:I"));
  EXPECT_FALSE(pinned("LFields;.unnamed:I"));
  EXPECT_FALSE(pinned("LFieldUser;.HANDLE:Ljava/lang/invoke/MethodHandle;"));
  EXPECT_FALSE(pins.contains(method_def("LFieldUser;.use:()V")));
  EXPECT_TRUE(pins.contains(base_cls));
  EXPECT_TRUE(pins.contains(sub_cls));
  EXPECT_FALSE(pins.contains(user_cls));
}

// `can_delete`, `root` and `can_change_signature` combine the keep state with
// the pins: a kept member and a pinned one are roots, a plain one is not. An
// external method is never deletable, and the pins hold no external member,
// even one that a handle names.
TEST_F(MethodUtilTest, gather_method_handle_pins_composed_queries) {
  ClassCreator lib(DexType::make_type("LLib;"));
  lib.set_super(type::java_lang_Object());
  lib.set_external();
  auto* external =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LLib;.external:()V"));
  external->set_access(ACC_PUBLIC | ACC_STATIC);
  external->set_external();
  lib.add_method(external);
  lib.create();
  auto* foo = make_class_with_methods("LFoo;", type::java_lang_Object(),
                                      {
                                          R"(
    (method (public static) "LFoo;.plain:()V" ((return-void)))
  )",
                                          R"(
    (method (public static) "LFoo;.kept:()V" ((return-void)))
  )",
                                          R"(
    (method (public static) "LFoo;.pinned:()V" ((return-void)))
  )",
                                      });
  auto* user = make_class_with_methods("LUser;", type::java_lang_Object(), {R"(
    (method (public static) "LUser;.use:()V"
     (
      (const-method-handle invoke-static "LFoo;.pinned:()V")
      (move-result-pseudo-object v0)
      (const-method-handle invoke-static "LLib;.external:()V")
      (move-result-pseudo-object v0)
      (return-void)
     )
    )
  )"});
  auto* plain = DexMethod::get_method("LFoo;.plain:()V")->as_def();
  auto* kept = DexMethod::get_method("LFoo;.kept:()V")->as_def();
  kept->rstate.set_root();
  auto* pinned = DexMethod::get_method("LFoo;.pinned:()V")->as_def();

  auto pins = method::gather_method_handle_pins({foo, user});

  EXPECT_FALSE(pins.contains(plain));
  EXPECT_TRUE(pins.can_delete(plain));
  EXPECT_FALSE(pins.root(plain));
  EXPECT_TRUE(pins.can_change_signature(plain));

  EXPECT_FALSE(pins.contains(kept));
  EXPECT_FALSE(pins.can_delete(kept));
  EXPECT_TRUE(pins.root(kept));
  EXPECT_FALSE(pins.can_change_signature(kept));

  EXPECT_TRUE(pins.contains(pinned));
  EXPECT_TRUE(::can_delete(pinned));
  EXPECT_FALSE(pins.can_delete(pinned));
  EXPECT_TRUE(pins.root(pinned));
  EXPECT_TRUE(method::can_change_signature(pinned));
  EXPECT_FALSE(pins.can_change_signature(pinned));

  EXPECT_FALSE(pins.contains(external));
  EXPECT_FALSE(pins.can_delete(external));
  EXPECT_TRUE(pins.root(external));

  EXPECT_TRUE(pins.contains(foo));
  EXPECT_FALSE(pins.can_delete(foo));
  EXPECT_TRUE(pins.can_delete(user));
}

// When no method handle was ever published, the program holds none, and the
// pins are empty.
TEST_F(MethodUtilTest, gather_method_handle_pins_without_handles) {
  auto* foo = make_class_with_methods("LFoo;", type::java_lang_Object(), {R"(
    (method (public static) "LFoo;.run:()V"
     ((invoke-static () "LFoo;.run:()V") (return-void)))
  )"});
  ASSERT_FALSE(g_redex->has_method_handles());

  auto pins = method::gather_method_handle_pins({foo});

  EXPECT_FALSE(pins.contains(foo));
  EXPECT_FALSE(pins.contains(method_def("LFoo;.run:()V")));
  EXPECT_FALSE(pins.is_callee(method_def("LFoo;.run:()V")));
}

// A method handle that code holds but that was never published breaks what the
// collector assumes; with `slow_invariants_debug`, it reports the handle.
TEST_F(MethodUtilTest, gather_method_handle_pins_rejects_unpublished_handle) {
  auto* foo = make_class_with_methods("LFoo;", type::java_lang_Object(), {R"(
    (method (public static) "LFoo;.run:()V" ((return-void)))
  )"});
  auto unpublished = std::make_unique<DexMethodHandle>(
      METHOD_HANDLE_TYPE_INVOKE_STATIC, DexMethod::get_method("LFoo;.run:()V"));
  auto* code = DexMethod::get_method("LFoo;.run:()V")->as_def()->get_code();
  code->set_registers_size(1);
  auto ret = code->begin();
  code->insert_before(ret, (new IRInstruction(OPCODE_CONST_METHOD_HANDLE))
                               ->set_methodhandle(unpublished.get()));
  code->insert_before(
      ret, (new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))->set_dest(0));
  ASSERT_FALSE(g_redex->has_method_handles());
  const bool slow_invariants = slow_invariants_debug;
  slow_invariants_debug = true;
  ScopeGuard restore_slow_invariants{
      [slow_invariants]() { slow_invariants_debug = slow_invariants; }};

  EXPECT_THROW((void)method::gather_method_handle_pins({foo}), RedexException);
}

// class Base extends Missing {} // Missing is not in the input
// class Sub extends Base { public void m() {} }
// class Other { public void m() {} }
// class Known { static void known(Sub s) { s.m(); } }
// class Unknown { static void unknown(Base b) { b.m(); } }
//
// `s.m()` resolves, so it contributes nothing. `b.m()` resolves to no method,
// so it contributes the methods with its name and prototype that may run on a
// `Base`: `Sub.m()`, but not `Other.m()`.
TEST_F(MethodUtilTest, gather_possible_targets_of_unknown_calls) {
  create_object_class();
  auto make_class = [](const char* name, DexType* super,
                       const std::vector<const char*>& methods) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(super);
    for (const auto* method : methods) {
      creator.add_method(assembler::method_from_string(method));
    }
    return creator.create();
  };
  auto* base = make_class("LBase;", DexType::make_type("LMissing;"), {});
  auto* sub = make_class("LSub;", base->get_type(), {R"(
    (method (public) "LSub;.m:()V" ((return-void)))
  )"});
  auto* other = make_class("LOther;", type::java_lang_Object(), {R"(
    (method (public) "LOther;.m:()V" ((return-void)))
  )"});
  auto* known = make_class("LKnown;", type::java_lang_Object(), {R"(
    (method (public static) "LKnown;.known:(LSub;)V"
     (
      (load-param-object v0)
      (invoke-virtual (v0) "LSub;.m:()V")
      (return-void)
     )
    )
  )"});
  auto* unknown = make_class("LUnknown;", type::java_lang_Object(), {R"(
    (method (public static) "LUnknown;.unknown:(LBase;)V"
     (
      (load-param-object v0)
      (invoke-virtual (v0) "LBase;.m:()V")
      (return-void)
     )
    )
  )"});

  EXPECT_EQ(method::gather_possible_targets_of_unknown_calls(
                {base, sub, other, known})
                .size(),
            0);
  auto targets = method::gather_possible_targets_of_unknown_calls(
      {base, sub, other, known, unknown});
  EXPECT_EQ(targets.size(), 1);
  EXPECT_EQ(targets.count(DexMethod::get_method("LSub;.m:()V")->as_def()), 1);
}

// class B { static void g(int x) {} static void h(int x) {} }
// class Sub extends B {}
// class Caller { static void use() { Sub.g(1); } }  // no_optimizations
// class Plain { static void use() { B.h(1); } }
//
// no_optimizations code calls `B.g(int)` through `Sub`, so it keeps its
// signature. `B.h(int)` has only a call that a pass can rewrite.
TEST_F(MethodUtilTest, gather_signature_pins) {
  create_object_class();
  auto* b = make_class_with_methods("LB;", type::java_lang_Object(),
                                    {
                                        R"(
    (method (public static) "LB;.g:(I)V" ((load-param v0) (return-void)))
  )",
                                        R"(
    (method (public static) "LB;.h:(I)V" ((load-param v0) (return-void)))
  )",
                                    });
  auto* sub = make_class_with_methods("LSub;", b->get_type(), {});
  auto* caller =
      make_class_with_methods("LCaller;", type::java_lang_Object(), {R"(
    (method (public static) "LCaller;.use:()V"
     (
      (const v0 1)
      (invoke-static (v0) "LSub;.g:(I)V")
      (return-void)
     )
    )
  )"});
  auto* plain =
      make_class_with_methods("LPlain;", type::java_lang_Object(), {R"(
    (method (public static) "LPlain;.use:()V"
     (
      (const v0 1)
      (invoke-static (v0) "LB;.h:(I)V")
      (return-void)
     )
    )
  )"});
  const_cast<DexMethod*>(method_def("LCaller;.use:()V"))
      ->rstate.set_no_optimizations();

  auto pins = method::gather_signature_pins({b, sub, caller, plain});

  EXPECT_FALSE(pins.can_change_signature(method_def("LB;.g:(I)V")));
  EXPECT_TRUE(pins.can_change_signature(method_def("LB;.h:(I)V")));
  EXPECT_TRUE(pins.can_change_signature(method_def("LPlain;.use:()V")));
  EXPECT_FALSE(pins.can_change_signature(method_def("LCaller;.use:()V")));
  // `Caller.use` keeps its signature for its own no_optimizations bit, which
  // `contains` does not ask: no call pins it.
  EXPECT_TRUE(pins.contains(method_def("LB;.g:(I)V")));
  EXPECT_FALSE(pins.contains(method_def("LB;.h:(I)V")));
  EXPECT_FALSE(pins.contains(method_def("LCaller;.use:()V")));
}

// class Caller { static void use() { Lib.external(); } }  // no_optimizations
//
// The pins hold no external method, though no_optimizations code calls one:
// no pass changes an external method's signature.
TEST_F(MethodUtilTest, gather_signature_pins_holds_no_external_method) {
  create_object_class();
  ClassCreator lib(DexType::make_type("LLib;"));
  lib.set_super(type::java_lang_Object());
  lib.set_external();
  auto* external =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LLib;.external:()V"));
  external->set_access(ACC_PUBLIC | ACC_STATIC);
  external->set_external();
  lib.add_method(external);
  lib.create();
  auto* caller =
      make_class_with_methods("LCaller;", type::java_lang_Object(), {R"(
    (method (public static) "LCaller;.use:()V"
     (
      (invoke-static () "LLib;.external:()V")
      (return-void)
     )
    )
  )"});
  const_cast<DexMethod*>(method_def("LCaller;.use:()V"))
      ->rstate.set_no_optimizations();

  auto pins = method::gather_signature_pins({caller});

  EXPECT_FALSE(pins.contains(external));
}

// interface I { void kept(); void plain(); static void keptStatic() {} }
// @interface A { int value(); }
// class C { void kept() {} }
// where keep rules keep I.kept(), I.keptStatic() and C.kept().
TEST_F(MethodUtilTest, may_run_runtime_implementation) {
  auto make = [](const char* signature, DexAccessFlags access,
                 bool is_virtual) {
    return DexMethod::make_method(signature)->make_concrete(access, is_virtual);
  };
  auto make_class = [](const char* name, DexAccessFlags access,
                       const std::vector<DexMethod*>& methods) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.set_access(access);
    for (auto* method : methods) {
      creator.add_method(method);
    }
    return creator.create();
  };
  const auto interface = ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT;
  auto* kept = make("LI;.kept:()V", ACC_PUBLIC | ACC_ABSTRACT, true);
  kept->rstate.set_root();
  auto* plain = make("LI;.plain:()V", ACC_PUBLIC | ACC_ABSTRACT, true);
  auto* kept_static =
      make("LI;.keptStatic:()V", ACC_PUBLIC | ACC_STATIC, false);
  kept_static->rstate.set_root();
  auto* i = make_class("LI;", interface, {kept, plain, kept_static});
  auto* value = make("LA;.value:()I", ACC_PUBLIC | ACC_ABSTRACT, true);
  auto* a = make_class("LA;", interface | ACC_ANNOTATION, {value});
  auto* c_kept = make("LC;.kept:()V", ACC_PUBLIC, true);
  c_kept->rstate.set_root();
  auto* c = make_class("LC;", ACC_PUBLIC, {c_kept});

  // A class created at run time, such as a Proxy, may implement I.kept().
  EXPECT_TRUE(method::may_have_runtime_implementations(kept));
  EXPECT_TRUE(
      method::may_run_runtime_implementation(OPCODE_INVOKE_INTERFACE, i, kept));
  // Exercises L08: neither helper allows a Proxy implementation of I.plain(),
  // which is not a root and may be renamed.
  EXPECT_FALSE(method::may_have_runtime_implementations(plain));
  EXPECT_FALSE(method::may_run_runtime_implementation(OPCODE_INVOKE_INTERFACE,
                                                      i, plain));
  // An instance of such a class is the receiver only of an invoke-interface
  // whose receiver is known to be an instance of an interface.
  EXPECT_FALSE(
      method::may_run_runtime_implementation(OPCODE_INVOKE_SUPER, i, kept));
  EXPECT_FALSE(
      method::may_run_runtime_implementation(OPCODE_INVOKE_VIRTUAL, c, kept));
  EXPECT_FALSE(method::may_have_runtime_implementations(c_kept));
  // The runtime creates the instances of an annotation interface.
  EXPECT_TRUE(method::may_have_runtime_implementations(value));
  EXPECT_TRUE(method::may_be_implemented_at_run_time(a, value));
  EXPECT_TRUE(method::may_run_runtime_implementation(OPCODE_INVOKE_INTERFACE, a,
                                                     value));
  // A static method has no implementations, but an invoke-interface of one is
  // judged by the method's keep state alone.
  EXPECT_FALSE(method::may_have_runtime_implementations(kept_static));
  EXPECT_TRUE(method::may_run_runtime_implementation(OPCODE_INVOKE_INTERFACE, i,
                                                     kept_static));
  EXPECT_TRUE(method::may_be_implemented_at_run_time(i, kept_static));
}

TEST_F(MethodUtilTest, runs_method_handle_target) {
  EXPECT_TRUE(method::runs_method_handle_target(DexMethod::make_method(
      "Ljava/lang/invoke/MethodHandle;.invokeWithArguments:([Ljava/lang/"
      "Object;)Ljava/lang/Object;")));
  EXPECT_TRUE(method::runs_method_handle_target(DexMethod::make_method(
      "Ljava/lang/invoke/MethodHandle;.invokeWithArguments:(Ljava/util/"
      "List;)Ljava/lang/Object;")));
  EXPECT_FALSE(method::runs_method_handle_target(DexMethod::make_method(
      "Ljava/lang/invoke/MethodHandle;.type:()Ljava/lang/invoke/MethodType;")));
  EXPECT_FALSE(method::runs_method_handle_target(
      DexMethod::make_method("LFoo;.invokeWithArguments:()V")));
}

namespace {

// A class `Lredex/$EnumUtils;` whose `values(int)` writes a static field of
// another class.
DexClass* make_enum_utils_lookalike() {
  ClassCreator creator(DexType::make_type("Lredex/$EnumUtils;"));
  creator.set_super(type::java_lang_Object());
  auto* values = assembler::method_from_string(R"(
    (method (public static) "Lredex/$EnumUtils;.values:(I)[Ljava/lang/Integer;"
      (
        (load-param v0)
        (sput v0 "LSideEffect;.count:I")
        (new-array v0 "[Ljava/lang/Integer;")
        (move-result-pseudo-object v1)
        (return-object v1)
      )
    )
  )");
  values->set_deobfuscated_name(show(values));
  creator.add_method(values);
  auto* cls = creator.create();
  cls->rstate.set_generated();
  return cls;
}

} // namespace

TEST_F(MethodUtilTest, enum_utils_values_of_recorded_holder_is_clinit_benign) {
  auto* cls = make_enum_utils_lookalike();
  enum_utils::record_holder(cls);
  EXPECT_TRUE(method::is_clinit_invoked_method_benign(DexMethod::get_method(
      "Lredex/$EnumUtils;.values:(I)[Ljava/lang/Integer;")));
}

// An input class named `redex.$EnumUtils`, which a pass that adds methods to
// it may also mark generated, is not OptimizeEnumsPass's holder.
TEST_F(MethodUtilTest, enum_utils_values_of_input_class_is_not_clinit_benign) {
  make_enum_utils_lookalike();
  EXPECT_FALSE(method::is_clinit_invoked_method_benign(DexMethod::get_method(
      "Lredex/$EnumUtils;.values:(I)[Ljava/lang/Integer;")));
}

TEST_F(MethodUtilTest, enum_utils_values_is_clinit_benign) {
  auto make_class = [](std::string_view name, bool recorded) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    auto* cls = creator.create();
    cls->rstate.set_generated();
    if (recorded) {
      enum_utils::record_holder(cls);
    }
  };
  auto values = [](std::string_view cls) {
    return DexMethod::make_method(std::string(cls) +
                                  ".values:(I)[Ljava/lang/Integer;");
  };
  make_class("Lredex/$EnumUtils;", /* recorded */ true);
  make_class("Lredex/$EnumUtils$u;", /* recorded */ true);
  // An input class that only has a holder name.
  make_class("Lredex/$EnumUtils$u$u;", /* recorded */ false);

  EXPECT_TRUE(
      method::is_clinit_invoked_method_benign(values("Lredex/$EnumUtils;")));
  EXPECT_TRUE(
      method::is_clinit_invoked_method_benign(values("Lredex/$EnumUtils$u;")));
  EXPECT_FALSE(method::is_clinit_invoked_method_benign(
      values("Lredex/$EnumUtils$u$u;")));
  // A method of a holder with that name but another signature.
  EXPECT_FALSE(method::is_clinit_invoked_method_benign(
      DexMethod::make_method("Lredex/$EnumUtils;.values:()V")));
}

TEST_F(MethodUtilTest, is_array_clone) {
  EXPECT_TRUE(method::is_array_clone(
      DexMethod::make_method("[I.clone:()Ljava/lang/Object;")));
  EXPECT_TRUE(method::is_array_clone(DexMethod::make_method(
      "[Ljava/lang/String;.clone:()Ljava/lang/Object;")));
  EXPECT_FALSE(method::is_array_clone(
      DexMethod::make_method("Ljava/lang/Object;.clone:()Ljava/lang/Object;")));
  EXPECT_FALSE(method::is_array_clone(
      DexMethod::make_method("[I.clone:(I)Ljava/lang/Object;")));
}

TEST_F(MethodUtilTest, get_param_type) {
  auto* method = DexMethod::make_method("LFoo;.bar:(IJ)V");
  EXPECT_EQ(method::get_param_type(/* is_static */ false, method, 0),
            DexType::make_type("LFoo;"));
  EXPECT_EQ(method::get_param_type(/* is_static */ false, method, 2),
            type::_long());
  EXPECT_EQ(method::get_param_type(/* is_static */ true, method, 0),
            type::_int());
}
