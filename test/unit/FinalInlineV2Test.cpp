/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <set>
#include <sstream>

#include "Creators.h"
#include "DexAccess.h"
#include "EditableCfgAdapter.h"
#include "FinalInlineV2.h"
#include "IFieldAnalysisUtil.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "InitDeps.h"
#include "MethodOverrideGraph.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "Show.h"
#include "Walkers.h"

struct FinalInlineTest : public RedexTest {
 public:
  void SetUp() override {
    // Every superclass chain ends at java.lang.Object, which resolves to a
    // DexClass in an app build. Without it, Object is a superclass missing from
    // the input, and a method that no class of a superclass chain declares has
    // an unknown inherited implementation.
    create_object_class();
    // `Object()` resolves in an app build too, but create_object_class() does
    // not declare it. Code that sees it unresolved, such as the static field
    // analysis of class initializers, treats it as a call it cannot see.
    auto* object_ctor_ref =
        DexMethod::make_method("Ljava/lang/Object;.<init>:()V");
    auto* object_ctor = dynamic_cast<DexMethod*>(object_ctor_ref);
    object_ctor->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
    object_ctor->set_external();
    type_class(type::java_lang_Object())->add_method(object_ctor);
    m_cc = std::make_unique<ClassCreator>(DexType::make_type("LFoo;"));
    m_cc->set_super(type::java_lang_Object());
  }

 protected:
  DexField* create_field_with_zero_value(const char* name,
                                         ClassCreator* class_creator,
                                         DexAccessFlags access = ACC_PUBLIC |
                                                                 ACC_STATIC) {
    auto* field = dynamic_cast<DexField*>(DexField::make_field(name));
    field->make_concrete(access,
                         DexEncodedValue::zero_for_type(field->get_type()));
    class_creator->add_field(field);
    return field;
  }

  void add_instance_field(const char* name,
                          DexAccessFlags access = ACC_PRIVATE) {
    auto* ref = DexField::make_field(name);
    auto* field = ref->make_concrete(access);
    m_cc->add_field(field);
  }

  // Adds `final int count` to Foo.
  void add_count_field() {
    add_instance_field("LFoo;.count:I", ACC_PUBLIC | ACC_FINAL);
  }

  // Adds `static int getCount(Foo foo) { return foo.count; }` to Foo.
  DexMethod* add_count_reader() {
    auto* reader = assembler::method_from_string(R"(
      (method (public static) "LFoo;.getCount:(LFoo;)I"
        ((load-param-object v0)
         (iget v0 "LFoo;.count:I")
         (move-result-pseudo v0)
         (return v0)))
    )");
    m_cc->add_method(reader);
    return reader;
  }

  // Adds to Foo the constructor
  //   Foo() {
  //     count = 2;
  //     Registry.saved = this;
  //     ((String) null).length();  // always throws
  //   }
  void add_constructor_that_always_throws() {
    m_cc->add_method(assembler::method_from_string(R"(
      (method (public constructor) "LFoo;.<init>:()V"
        ((load-param-object v0)
         (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
         (const v1 2)
         (iput v1 v0 "LFoo;.count:I")
         (sput-object v0 "LRegistry;.saved:LFoo;")
         (const v2 0)
         (invoke-virtual (v2) "Ljava/lang/String;.length:()I")
         (return-void)))
    )"));
  }

  // Adds `final Object name` and `Object getName() { return name; }` to Foo.
  void add_name_field_and_getter() {
    add_instance_field("LFoo;.name:Ljava/lang/Object;",
                       ACC_PRIVATE | ACC_FINAL);
    m_cc->add_method(assembler::method_from_string(R"(
      (method (public) "LFoo;.getName:()Ljava/lang/Object;"
        ((load-param-object v0)
         (iget-object v0 "LFoo;.name:Ljava/lang/Object;")
         (move-result-pseudo-object v0)
         (return-object v0)))
    )"));
  }

  // Creates `Registry`:
  //   class Registry {
  //     static Foo saved;
  //     static int seen;
  //     static Foo same(Foo foo) { return foo; }
  //     static void observe() { seen = saved.count; }
  //   }
  // and returns observe().
  DexMethod* create_registry(std::vector<DexClass*>* classes) {
    ClassCreator cc(DexType::make_type("LRegistry;"));
    cc.set_super(type::java_lang_Object());
    create_field_with_zero_value("LRegistry;.saved:LFoo;", &cc);
    create_field_with_zero_value("LRegistry;.seen:I", &cc);
    cc.add_method(assembler::method_from_string(R"(
      (method (public static) "LRegistry;.same:(LFoo;)LFoo;"
        ((load-param-object v0)
         (return-object v0)))
    )"));
    auto* observe = assembler::method_from_string(R"(
      (method (public static) "LRegistry;.observe:()V"
        ((sget-object "LRegistry;.saved:LFoo;")
         (move-result-pseudo-object v0)
         (iget v0 "LFoo;.count:I")
         (move-result-pseudo v1)
         (sput v1 "LRegistry;.seen:I")
         (return-void)))
    )");
    cc.add_method(observe);
    classes->push_back(cc.create());
    return observe;
  }

  // The code of Registry.observe() once its read of count is replaced by
  // `value`.
  static std::unique_ptr<IRCode> make_inlined_observe_code(int value) {
    return assembler::ircode_from_string(R"(
      (
        (sget-object "LRegistry;.saved:LFoo;")
        (move-result-pseudo-object v0)
        (const v1 )" + std::to_string(value) +
                                         R"()
        (sput v1 "LRegistry;.seen:I")
        (return-void)
      )
    )");
  }

  // Creates `Linker`, whose link() stores only its second argument:
  //   class Linker {
  //     static Callback other;
  //     static Callback saved;
  //     static int seen;
  //     static void link(Callback first, Callback second) { saved = second; }
  //     static void observe() { seen = ((Foo) saved).count; }
  //   }
  // and returns observe().
  DexMethod* create_linker(std::vector<DexClass*>* classes) {
    ClassCreator cc(DexType::make_type("LLinker;"));
    cc.set_super(type::java_lang_Object());
    create_field_with_zero_value("LLinker;.other:LCallback;", &cc);
    create_field_with_zero_value("LLinker;.saved:LCallback;", &cc);
    create_field_with_zero_value("LLinker;.seen:I", &cc);
    cc.add_method(assembler::method_from_string(R"(
      (method (public static) "LLinker;.link:(LCallback;LCallback;)V"
        ((load-param-object v0)
         (load-param-object v1)
         (sput-object v1 "LLinker;.saved:LCallback;")
         (return-void)))
    )"));
    auto* observe = assembler::method_from_string(R"(
      (method (public static) "LLinker;.observe:()V"
        ((sget-object "LLinker;.saved:LCallback;")
         (move-result-pseudo-object v0)
         (check-cast v0 "LFoo;")
         (move-result-pseudo-object v0)
         (iget v0 "LFoo;.count:I")
         (move-result-pseudo v1)
         (sput v1 "LLinker;.seen:I")
         (return-void)))
    )");
    cc.add_method(observe);
    classes->push_back(cc.create());
    return observe;
  }

  // Runs FinalInlinePassV2 alone through a PassManager with its default
  // configuration, so that its run_pass gathers the fields.
  static void run_configured_pass(const Scope& scope) {
    FinalInlinePassV2 pass;
    PassManager manager({&pass});
    ConfigFiles config(Json::nullValue);
    config.parse_global_config();
    DexStore store("classes");
    store.add_classes(scope);
    std::vector<DexStore> stores;
    stores.emplace_back(std::move(store));
    manager.run_passes(stores, config);
  }

  static void run(
      const Scope& scope,
      const XStoreRefs* xstores,
      bool create_init_class_insns = false,
      const UnorderedSet<std::string>& allowlist_method_names = {}) {
    ConfigFiles conf = ConfigFiles(Json::nullValue);
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, create_init_class_insns);
    walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
    int min_sdk = 0;
    constant_propagation::NullCheckMethods state;
    auto method_override_graph = method_override_graph::build_graph(scope);
    const auto method_handle_pins = method::gather_method_handle_pins(scope);
    FinalInlinePassV2::run(scope, conf, min_sdk, init_classes_with_side_effects,
                           xstores, state, *method_override_graph,
                           method_handle_pins);

    const auto constructor_only_ifields =
        constant_propagation::gather_constructor_only_ifields(
            scope, local_pointers::analyze_constructors(scope, {}),
            method_handle_pins);
    auto inferable_ifields = constant_propagation::gather_inferable_ifields(
        scope, constructor_only_ifields, allowlist_method_names,
        *method_override_graph);
    FinalInlinePassV2::run_inline_ifields(
        scope, conf, min_sdk, init_classes_with_side_effects, xstores,
        inferable_ifields, constructor_only_ifields, state);
    walk::code(scope, [&](DexMethod*, IRCode& code) { code.clear_cfg(); });
  }

  // Creates the interface `Comparator`, which is not part of the app, and its
  // app implementation
  //   class ByMode implements Comparator<String> {
  //     public int compare(String a, String b) { return Foo.MODE; }
  //   }
  static DexClass* create_by_mode() {
    ClassCreator comparator_cc(DexType::make_type("Ljava/util/Comparator;"));
    comparator_cc.set_super(type::java_lang_Object());
    comparator_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    comparator_cc.set_external();
    auto* compare = dynamic_cast<DexMethod*>(
        DexMethod::make_method("Ljava/util/Comparator;.compare:(Ljava/lang/"
                               "Object;Ljava/lang/Object;)I"));
    compare->set_access(ACC_PUBLIC | ACC_ABSTRACT);
    compare->set_virtual(true);
    compare->set_external();
    comparator_cc.add_method(compare);
    comparator_cc.create();

    ClassCreator by_mode_cc(DexType::make_type("LByMode;"));
    by_mode_cc.set_super(type::java_lang_Object());
    by_mode_cc.add_interface(DexType::make_type("Ljava/util/Comparator;"));
    by_mode_cc.add_method(assembler::method_from_string(R"(
      (method (public constructor) "LByMode;.<init>:()V"
       (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (return-void)
       )
      )
    )"));
    by_mode_cc.add_method(assembler::method_from_string(R"(
      (method (public) "LByMode;.compare:(Ljava/lang/Object;Ljava/lang/Object;)I"
       (
        (load-param-object v0)
        (load-param-object v1)
        (load-param-object v2)
        (sget "LFoo;.MODE:I")
        (move-result-pseudo v3)
        (return v3)
       )
      )
    )"));
    return by_mode_cc.create();
  }

  // Creates the class javac emits for `new Object() { ... }` in a constructor
  // of Foo. It keeps Foo.this in its field this$0:
  //   class Foo$1 { final Foo this$0; Foo$1(Foo f) { super(); this$0 = f; } }
  // (javac may store this$0 before calling super(); the tests do not depend
  // on that order.)
  static DexClass* create_capturing_anonymous_class() {
    ClassCreator cc(DexType::make_type("LFoo$1;"));
    cc.set_super(type::java_lang_Object());
    auto* outer_ref = DexField::make_field("LFoo$1;.this$0:LFoo;");
    cc.add_field(outer_ref->make_concrete(ACC_FINAL | ACC_SYNTHETIC));
    cc.add_method(assembler::method_from_string(R"(
      (method (public constructor) "LFoo$1;.<init>:(LFoo;)V"
        ((load-param-object v0)
         (load-param-object v1)
         (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
         (iput-object v1 v0 "LFoo$1;.this$0:LFoo;")
         (return-void)))
    )"));
    return cc.create();
  }

  // Creates the class `Enum`, which is not part of the app, with its
  // constructor and `toString`.
  static void create_enum() {
    ClassCreator enum_cc(type::java_lang_Enum());
    enum_cc.set_super(type::java_lang_Object());
    enum_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
    enum_cc.set_external();
    auto* enum_init = dynamic_cast<DexMethod*>(DexMethod::make_method(
        "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V"));
    enum_init->set_access(ACC_PROTECTED | ACC_CONSTRUCTOR);
    enum_init->set_external();
    enum_cc.add_method(enum_init);
    auto* enum_to_string = dynamic_cast<DexMethod*>(DexMethod::make_method(
        "Ljava/lang/Enum;.toString:()Ljava/lang/String;"));
    enum_to_string->set_access(ACC_PUBLIC);
    enum_to_string->set_virtual(true);
    enum_to_string->set_external();
    enum_cc.add_method(enum_to_string);
    enum_cc.create();
  }

  // The instructions of `method` with opcode `op`, in order.
  static std::vector<const IRInstruction*> find_insns(DexMethod* method,
                                                      IROpcode op) {
    std::vector<const IRInstruction*> insns;
    for (const auto& mie : InstructionIterable(method->get_code())) {
      if (mie.insn->opcode() == op) {
        insns.push_back(mie.insn);
      }
    }
    return insns;
  }

  // gather_inferable_ifields's observed_from for the classes in `scope`: for
  // each field that code may read during construction, the constructor
  // instructions at or after which it may.
  static UnorderedMap<const DexFieldRef*, std::set<const IRInstruction*>>
  gather_observed_from(const Scope& scope) {
    walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
    auto inferable = constant_propagation::gather_inferable_ifields(
        scope,
        constant_propagation::gather_constructor_only_ifields(
            scope, local_pointers::analyze_constructors(scope, {}),
            method::gather_method_handle_pins(scope)),
        {}, *method_override_graph::build_graph(scope));
    walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
    UnorderedMap<const DexFieldRef*, std::set<const IRInstruction*>>
        observed_from;
    for (const auto& [field, insns] :
         UnorderedIterable(inferable.observed_from)) {
      observed_from[field].insert(insns.begin(), insns.end());
    }
    return observed_from;
  }

  // Returns keeps_final_value_from for Foo.count, treating each call of
  // Registry.observe() in Foo's only constructor as an observation. A constant
  // propagation of the constructor with ConstructorFieldAnalyzer and
  // PrimitiveAnalyzer gives the field's values; the final value is the one at
  // the end of construction.
  bool count_keeps_final_value_from_observe(const std::string& ctor_code) {
    add_count_field();
    auto* ctor = assembler::method_from_string(
        R"((method (public constructor) "LFoo;.<init>:()V" )" + ctor_code +
        ")");
    m_cc->add_method(ctor);
    auto* cls = m_cc->create();
    auto* count = cls->get_ifields().front();
    ctor->get_code()->build_cfg();
    auto& cfg = ctor->get_code()->cfg();
    cfg.calculate_exit_block();
    const auto class_fields =
        constant_propagation::ClassConstructorFields::create(cls, {}, {count});
    ConstantEnvironment env;
    env.set(count, SignedConstantDomain(0));
    class_fields.initialize_fields(ctor, {count}, &env);
    constant_propagation::intraprocedural::FixpointIterator intra_cp(
        cfg,
        InstructionAnalyzerCombiner<
            constant_propagation::ConstructorFieldAnalyzer,
            constant_propagation::PrimitiveAnalyzer>(
            &class_fields.constructors.at(ctor), nullptr));
    intra_cp.run(env);
    constant_propagation::ObservedFrom observed_from;
    for (const auto& mie : cfg::InstructionIterable(cfg)) {
      if (mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
          show(mie.insn->get_method()) == "LRegistry;.observe:()V") {
        observed_from.push_back(mie.insn);
      }
    }
    always_assert(!observed_from.empty());
    const auto final_value =
        intra_cp.get_exit_state_at(cfg.exit_block()).get(count);
    return constant_propagation::keeps_final_value_from(
        cfg, intra_cp, count, observed_from, final_value);
  }

  std::unique_ptr<ClassCreator> m_cc;
};

TEST_F(FinalInlineTest, finalFieldOfMultiConstructorClassIsEligible) {
  auto* count = DexField::make_field("LFoo;.count:I")
                    ->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(count);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7) (iput v1 v0 "LFoo;.count:I") (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(I)V"
      ((load-param-object v0) (load-param v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput v1 v0 "LFoo;.count:I") (return-void)))
  )"));
  auto* cls = m_cc->create();
  const Scope scope{cls};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  // Both constructors store `count` only through `this`.
  auto eligible =
      constant_propagation::gather_safely_inferable_ifield_candidates(
          scope,
          constant_propagation::gather_constructor_only_ifields(
              scope, local_pointers::analyze_constructors(scope, {}),
              method::gather_method_handle_pins(scope)),
          {}, *method_override_graph::build_graph(scope));
  EXPECT_EQ(eligible.count(count), 1u);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
}

TEST_F(FinalInlineTest, storeOfExcludedConstructorIsNotConstructorOnly) {
  auto* count = DexField::make_field("LFoo;.count:I")
                    ->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(count);
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7) (iput v1 v0 "LFoo;.count:I") (return-void)))
  )");
  m_cc->add_method(ctor);
  auto* cls = m_cc->create();
  const Scope scope{cls};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  const auto analyzed = local_pointers::analyze_constructors(scope, {});
  EXPECT_EQ(constant_propagation::gather_constructor_only_ifields(
                scope, analyzed, method::gather_method_handle_pins(scope))
                .count(count),
            1u);
  // The constructor's code may differ at runtime.
  ctor->rstate.set_no_optimizations();
  EXPECT_EQ(constant_propagation::gather_constructor_only_ifields(
                scope, analyzed, method::gather_method_handle_pins(scope))
                .count(count),
            0u);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
}

TEST_F(FinalInlineTest, escapeObservesEveryFieldFromThere) {
  // class Foo {
  //   final int count;
  //   private int other;
  //   Foo() { count = 7; Registry.saved = this; }
  // }
  // Storing `this` in Registry.saved lets any code get the object and read
  // any field, so the store is recorded for both fields.
  std::vector<DexClass*> classes;
  create_registry(&classes);
  add_count_field();
  add_instance_field("LFoo;.other:I");
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (return-void)))
  )");
  m_cc->add_method(ctor);
  classes.push_back(m_cc->create());
  const auto escapes = find_insns(ctor, OPCODE_SPUT_OBJECT);

  auto observed_from = gather_observed_from(classes);

  const std::set<const IRInstruction*> from_escape(escapes.begin(),
                                                   escapes.end());
  EXPECT_EQ(observed_from[DexField::get_field("LFoo;.count:I")], from_escape);
  EXPECT_EQ(observed_from[DexField::get_field("LFoo;.other:I")], from_escape);
  EXPECT_EQ(observed_from.size(), 2u);
}

TEST_F(FinalInlineTest, callReadingOneFieldObservesOnlyThatField) {
  // class Foo {
  //   final int count;
  //   private int other;
  //   Foo() { count = 7; getCount(this); other = 3; }
  //   static int getCount(Foo foo) { return foo.count; }
  // }
  add_count_field();
  add_instance_field("LFoo;.other:I");
  add_count_reader();
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (invoke-static (v0) "LFoo;.getCount:(LFoo;)I")
       (const v1 3)
       (iput v1 v0 "LFoo;.other:I")
       (return-void)))
  )");
  m_cc->add_method(ctor);
  const Scope scope{m_cc->create()};
  const auto calls = find_insns(ctor, OPCODE_INVOKE_STATIC);

  auto observed_from = gather_observed_from(scope);

  EXPECT_EQ(observed_from[DexField::get_field("LFoo;.count:I")],
            std::set<const IRInstruction*>(calls.begin(), calls.end()));
  EXPECT_EQ(observed_from.count(DexField::get_field("LFoo;.other:I")), 0u);
}

TEST_F(FinalInlineTest, twoCallsReachingOneReaderAreBothRecorded) {
  // class Foo {
  //   final int count;
  //   Foo() { log(this); getCount(this); count = 7; }
  //   static void log(Foo foo) { getCount(foo); }
  //   static int getCount(Foo foo) { return foo.count; }
  // }
  // Visiting log() from the first call also visits getCount(). The second
  // call is recorded for count only if its visit reaches getCount() again.
  add_count_field();
  add_count_reader();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.log:(LFoo;)V"
      ((load-param-object v0)
       (invoke-static (v0) "LFoo;.getCount:(LFoo;)I")
       (return-void)))
  )"));
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.log:(LFoo;)V")
       (invoke-static (v0) "LFoo;.getCount:(LFoo;)I")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(ctor);
  const Scope scope{m_cc->create()};
  const auto calls = find_insns(ctor, OPCODE_INVOKE_STATIC);
  ASSERT_EQ(calls.size(), 2u);

  auto observed_from = gather_observed_from(scope);

  EXPECT_EQ(observed_from[DexField::get_field("LFoo;.count:I")],
            std::set<const IRInstruction*>(calls.begin(), calls.end()));
}

TEST_F(FinalInlineTest, externalCallObservesEveryField) {
  // class Foo {
  //   final int count;
  //   private int other;
  //   Foo() { count = 7; ExtSink.take(this); }
  // }
  // ExtSink is an external class, so take() runs code Redex cannot see.
  ClassCreator sink_cc(DexType::make_type("LExtSink;"));
  sink_cc.set_super(type::java_lang_Object());
  sink_cc.set_external();
  auto* take = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LExtSink;.take:(Ljava/lang/Object;)V"));
  take->set_access(ACC_PUBLIC | ACC_STATIC);
  take->set_external();
  sink_cc.add_method(take);
  sink_cc.create();
  add_count_field();
  add_instance_field("LFoo;.other:I");
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (invoke-static (v0) "LExtSink;.take:(Ljava/lang/Object;)V")
       (return-void)))
  )");
  m_cc->add_method(ctor);
  const Scope scope{m_cc->create()};
  const auto calls = find_insns(ctor, OPCODE_INVOKE_STATIC);
  ASSERT_EQ(calls.size(), 1u);

  auto observed_from = gather_observed_from(scope);

  const std::set<const IRInstruction*> from_call(calls.begin(), calls.end());
  EXPECT_EQ(observed_from[DexField::get_field("LFoo;.count:I")], from_call);
  EXPECT_EQ(observed_from[DexField::get_field("LFoo;.other:I")], from_call);
}

TEST_F(FinalInlineTest, valueStoredBeforeObservationIsKeptFromIt) {
  // Foo() { count = 7; Registry.observe(); }
  EXPECT_TRUE(count_keeps_final_value_from_observe(R"(
    ((load-param-object v0)
     (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
     (const v1 7)
     (iput v1 v0 "LFoo;.count:I")
     (invoke-static () "LRegistry;.observe:()V")
     (return-void))
  )"));
}

TEST_F(FinalInlineTest, valueStoredAfterObservationIsNotKeptFromIt) {
  // Foo() { Registry.observe(); count = 7; }
  // count is still 0 at the observe() call, which the helper treats as an
  // observation.
  EXPECT_FALSE(count_keeps_final_value_from_observe(R"(
    ((load-param-object v0)
     (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
     (invoke-static () "LRegistry;.observe:()V")
     (const v1 7)
     (iput v1 v0 "LFoo;.count:I")
     (return-void))
  )"));
}

TEST_F(FinalInlineTest, storeOfSameValueAfterObservationKeepsIt) {
  // Foo() { count = 7; Registry.observe(); count = 7; }
  EXPECT_TRUE(count_keeps_final_value_from_observe(R"(
    ((load-param-object v0)
     (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
     (const v1 7)
     (iput v1 v0 "LFoo;.count:I")
     (invoke-static () "LRegistry;.observe:()V")
     (iput v1 v0 "LFoo;.count:I")
     (return-void))
  )"));
}

TEST_F(FinalInlineTest, laterStoreInObservationBlockIsNotKept) {
  // Foo() { count = 7; Registry.observe(); count = 3; count = 7; }
  // The helper treats observe() as the point where other code may first get
  // the object. count holds 7 there and at the end, but a thread that gets the
  // object there may read 3.
  EXPECT_FALSE(count_keeps_final_value_from_observe(R"(
    ((load-param-object v0)
     (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
     (const v1 7)
     (iput v1 v0 "LFoo;.count:I")
     (invoke-static () "LRegistry;.observe:()V")
     (const v2 3)
     (iput v2 v0 "LFoo;.count:I")
     (iput v1 v0 "LFoo;.count:I")
     (return-void))
  )"));
}

TEST_F(FinalInlineTest, storeReachedThroughLoopBackEdgeIsNotKept) {
  // Foo() {
  //   boolean more = Registry.more;
  //   do { count = 3; count = 7; if (!more) break; Registry.observe(); }
  //   while (true);
  // }
  // The back edge runs `count = 3` again after observe(), in a block that
  // comes before the one that holds observe().
  EXPECT_FALSE(count_keeps_final_value_from_observe(R"(
    ((load-param-object v0)
     (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
     (sget "LRegistry;.more:Z")
     (move-result-pseudo v3)
     (:loop)
     (const v1 3)
     (iput v1 v0 "LFoo;.count:I")
     (const v1 7)
     (iput v1 v0 "LFoo;.count:I")
     (if-eqz v3 :end)
     (invoke-static () "LRegistry;.observe:()V")
     (goto :loop)
     (:end)
     (return-void))
  )"));
}

TEST_F(FinalInlineTest, storeInHandlerOfObservationIsNotKept) {
  // Foo() {
  //   count = 7;
  //   try { Registry.observe(); } catch (Throwable e) { count = 3; count = 7; }
  // }
  EXPECT_FALSE(count_keeps_final_value_from_observe(R"(
    ((load-param-object v0)
     (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
     (const v1 7)
     (iput v1 v0 "LFoo;.count:I")
     (.try_start a)
     (invoke-static () "LRegistry;.observe:()V")
     (.try_end a)
     (:after)
     (return-void)
     (.catch (a))
     (const v2 3)
     (iput v2 v0 "LFoo;.count:I")
     (iput v1 v0 "LFoo;.count:I")
     (goto :after))
  )"));
}

TEST_F(FinalInlineTest, observationOnBranchAfterStoreKeepsValue) {
  // Foo() {
  //   if (Registry.early) { count = 7; Registry.observe(); }
  //   else { count = 7; }
  // }
  EXPECT_TRUE(count_keeps_final_value_from_observe(R"(
    ((load-param-object v0)
     (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
     (sget "LRegistry;.early:Z")
     (move-result-pseudo v3)
     (const v1 7)
     (if-eqz v3 :late)
     (iput v1 v0 "LFoo;.count:I")
     (invoke-static () "LRegistry;.observe:()V")
     (return-void)
     (:late)
     (iput v1 v0 "LFoo;.count:I")
     (return-void))
  )"));
}

// FinalInlineV2 skips a class whose single constructor takes its own type, so
// the read that the superclass constructor's callback makes before `count` is
// set stays.
TEST_F(FinalInlineTest, ownTypeArgumentKeepsSuperclassCallbackRead) {
  ClassCreator base_cc(DexType::make_type("LBase;"));
  base_cc.set_super(type::java_lang_Object());
  base_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-virtual (v0) "LBase;.hook:()V") (return-void)))
  )"));
  base_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LBase;.hook:()V"
      ((load-param-object v0) (return-void)))
  )"));
  auto* base = base_cc.create();
  m_cc->set_super(base->get_type());
  auto* count = DexField::make_field("LFoo;.count:I")
                    ->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(count);
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LFoo;)V"
      ((load-param-object v0) (load-param-object v1)
       (invoke-direct (v0) "LBase;.<init>:()V")
       (const v2 7) (iput v2 v0 "LFoo;.count:I") (return-void)))
  )"));
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LFoo;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I") (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I") (return-void)))
  )");
  m_cc->add_method(hook);
  run({base, m_cc->create()}, nullptr);
  const auto output = assembler::to_string(hook->get_code());
  EXPECT_NE(output.find("iget"), std::string::npos) << output;
}

TEST_F(FinalInlineTest, constructorReadsOtherInstance) {
  auto* depth = DexField::make_field("LFoo;.depth:I")
                    ->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(depth);
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (instance-of v1 "LFoo;")
      (move-result-pseudo v2)
      (if-eqz v2 :root)
      (check-cast v1 "LFoo;")
      (move-result-pseudo-object v3)
      (iget v3 "LFoo;.depth:I")
      (move-result-pseudo v4)
      (add-int/lit v4 v4 1)
      (iput v4 v0 "LFoo;.depth:I")
      (return-void)
      (:root)
      (const v4 0)
      (iput v4 v0 "LFoo;.depth:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);

  run({m_cc->create()}, /* xstores */ nullptr);

  bool reads_parent_depth = false;
  for (auto& mie : InstructionIterable(ctor->get_code())) {
    if (mie.insn->opcode() == OPCODE_IGET && mie.insn->get_field() == depth) {
      reads_parent_depth = true;
    }
  }
  EXPECT_TRUE(reads_parent_depth) << show(ctor->get_code());
}

TEST_F(FinalInlineTest, constructorRetainsOtherInstanceZeroWrite) {
  m_cc->add_field(
      DexField::make_field("LFoo;.count:I")->make_concrete(ACC_PUBLIC));
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-static () "LRegistry;.current:()LFoo;")
      (move-result-object v2)
      (const v3 0)
      (iput v3 v2 "LFoo;.count:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);
  auto original = assembler::to_s_expr(ctor->get_code());

  run({m_cc->create()}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(ctor->get_code()), original);
}

TEST_F(FinalInlineTest, constructorTracksThisAliases) {
  m_cc->add_field(DexField::make_field("LFoo;.count:I")
                      ->make_concrete(ACC_PUBLIC | ACC_FINAL));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;Z)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (if-eqz v2 :other_path)
      (move-object v3 v0)
      (goto :join)
      (:other_path)
      (move-object v3 v0)
      (:join)
      (check-cast v3 "LFoo;")
      (move-result-pseudo-object v3)
      (const v4 7)
      (iput v4 v3 "LFoo;.count:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getCount:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.count:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);

  run({m_cc->create()}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, constructorReassignsThisRegister) {
  m_cc->add_field(
      DexField::make_field("LFoo;.count:I")->make_concrete(ACC_PUBLIC));
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (check-cast v1 "LFoo;")
      (move-result-pseudo-object v0)
      (const v2 0)
      (iput v2 v0 "LFoo;.count:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);
  auto original = assembler::to_s_expr(ctor->get_code());

  run({m_cc->create()}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(ctor->get_code()), original);
}

TEST_F(FinalInlineTest, constructorReadAfterThisEscapes) {
  auto* x = DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC);
  m_cc->add_field(x);
  create_field_with_zero_value("LFoo;.sObserved:I", m_cc.get());
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (invoke-static (v0) "LHelper;.mutate:(LFoo;)V")
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v2)
      (sput v2 "LFoo;.sObserved:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);
  // Another method writes x, so the helper may change it.
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public) "LFoo;.set:(I)V"
     ((load-param-object v0) (load-param v1)
      (iput v1 v0 "LFoo;.x:I") (return-void)))
  )"));

  run({m_cc->create()}, /* xstores */ nullptr);

  bool reads_x = false;
  for (auto& mie : InstructionIterable(ctor->get_code())) {
    if (mie.insn->opcode() == OPCODE_IGET && mie.insn->get_field() == x) {
      reads_x = true;
    }
  }
  EXPECT_TRUE(reads_x) << show(ctor->get_code());
}

TEST_F(FinalInlineTest, constructorReadAfterThisEscapesOfConstructorOnlyField) {
  auto* x = DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC);
  m_cc->add_field(x);
  create_field_with_zero_value("LFoo;.sObserved:I", m_cc.get());
  m_cc->add_field(DexField::make_field("LFoo;.sInstance:LFoo;")
                      ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  // Only this constructor writes x. Publishing `this` keeps x from being
  // inlined into other code, which may read it before the store, but no
  // code can change x.
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (sput-object v0 "LFoo;.sInstance:LFoo;")
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v2)
      (sput v2 "LFoo;.sObserved:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);

  run({m_cc->create()}, /* xstores */ nullptr);

  bool reads_x = false;
  for (auto& mie : InstructionIterable(ctor->get_code())) {
    if (mie.insn->opcode() == OPCODE_IGET && mie.insn->get_field() == x) {
      reads_x = true;
    }
  }
  EXPECT_FALSE(reads_x) << show(ctor->get_code());
}

TEST_F(FinalInlineTest, constructorKeepsFieldAfterSuperclassConstructor) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
     )
    )
  )"));
  auto* base = base_creator.create();
  m_cc->set_super(base->get_type());
  m_cc->add_field(DexField::make_field("LFoo;.count:I")
                      ->make_concrete(ACC_PUBLIC | ACC_FINAL));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LBase;.<init>:()V")
      (const v1 7)
      (iput v1 v0 "LFoo;.count:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getCount:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.count:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);

  run({base, m_cc->create()}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, constructorCallOnSameObjectCanOverwriteField) {
  auto* count =
      DexField::make_field("LFoo;.count:I")->make_concrete(ACC_PUBLIC);
  m_cc->add_field(count);
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  // Generated DEX: the constructor calls itself on the same uninitialized
  // object, and the inner call stores 7 before the outer one reads count.
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(I)V"
     (
      (load-param-object v0)
      (load-param v1)
      (const v2 1)
      (iput v2 v0 "LFoo;.count:I")
      (if-eqz v1 :base)
      (const v3 0)
      (invoke-direct (v0 v3) "LFoo;.<init>:(I)V")
      (iget v0 "LFoo;.count:I")
      (move-result-pseudo v2)
      (sput v2 "LFoo;.observed:I")
      (return-void)
      (:base)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v2 7)
      (iput v2 v0 "LFoo;.count:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);

  run({m_cc->create()}, /* xstores */ nullptr);

  bool reads_count = false;
  for (auto& mie : InstructionIterable(ctor->get_code())) {
    if (mie.insn->opcode() == OPCODE_IGET && mie.insn->get_field() == count) {
      reads_count = true;
    }
  }
  EXPECT_TRUE(reads_count) << show(ctor->get_code());
}

TEST_F(FinalInlineTest, constructorCallOnSameObjectStartsWithStoredField) {
  auto* count =
      DexField::make_field("LFoo;.count:I")->make_concrete(ACC_PUBLIC);
  m_cc->add_field(count);
  // Generated DEX: the outer call stores 1 and then calls the constructor
  // again on the same object, whose store of 0 replaces that 1.
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(I)V"
     (
      (load-param-object v0)
      (load-param v1)
      (if-eqz v1 :base)
      (const v2 1)
      (iput v2 v0 "LFoo;.count:I")
      (const v3 0)
      (invoke-direct (v0 v3) "LFoo;.<init>:(I)V")
      (return-void)
      (:base)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v2 0)
      (iput v2 v0 "LFoo;.count:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);

  run({m_cc->create()}, /* xstores */ nullptr);

  size_t stores = 0;
  for (auto& mie : InstructionIterable(ctor->get_code())) {
    if (mie.insn->opcode() == OPCODE_IPUT && mie.insn->get_field() == count) {
      ++stores;
    }
  }
  EXPECT_EQ(stores, 2u) << show(ctor->get_code());
}

TEST_F(FinalInlineTest, constructorWritesOtherInstance) {
  auto* count =
      DexField::make_field("LFoo;.count:I")->make_concrete(ACC_PUBLIC);
  m_cc->add_field(count);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-static () "LRegistry;.current:()LFoo;")
      (move-result-object v2)
      (const v3 7)
      (iput v3 v2 "LFoo;.count:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getCount:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.count:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto original = assembler::to_s_expr(reader->get_code());

  run({m_cc->create()}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

// Java:
//   class Foo implements Serializable {
//     transient final int marker;
//     Foo() { marker = 7; }
//     static int read(ObjectInputStream in) throws Exception {
//       return ((Foo) in.readObject()).marker;
//     }
//   }
// Deserialization creates a `Foo` without running its constructor and leaves
// the transient field `marker` 0, so the read must not become 7.
// Exercises L18.
TEST_F(FinalInlineTest, transientFieldReadAfterDeserializationKept) {
  m_cc->add_interface(DexType::make_type("Ljava/io/Serializable;"));
  m_cc->add_field(DexField::make_field("LFoo;.marker:I")
                      ->make_concrete(ACC_FINAL | ACC_TRANSIENT));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 7)
      (iput v1 v0 "LFoo;.marker:I")
      (return-void)
     )
    )
  )"));
  auto* read = assembler::method_from_string(R"(
    (method (public static) "LFoo;.read:(Ljava/io/ObjectInputStream;)I"
     (
      (load-param-object v0)
      (invoke-virtual (v0) "Ljava/io/ObjectInputStream;.readObject:()Ljava/lang/Object;")
      (move-result-object v0)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v0)
      (iget v0 "LFoo;.marker:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(read);
  auto original = assembler::to_s_expr(read->get_code());

  run({m_cc->create()}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, constructorMixedReceiverWriteIsNotInitialization) {
  m_cc->add_field(DexField::make_field("LFoo;.count:I")
                      ->make_concrete(ACC_PUBLIC | ACC_FINAL));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;Z)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (if-eqz v2 :other_path)
      (move-object v3 v0)
      (goto :join)
      (:other_path)
      (check-cast v1 "LFoo;")
      (move-result-pseudo-object v3)
      (:join)
      (const v4 7)
      (iput v4 v3 "LFoo;.count:I")
      (const v4 1)
      (iput v4 v0 "LFoo;.count:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getCount:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.count:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto original = assembler::to_s_expr(reader->get_code());

  run({m_cc->create()}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, encodeValues) {
  auto* field = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "LFoo;.bar:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(cls->get_clinit(), nullptr);
  EXPECT_EQ(field->get_static_value()->value(), 1);
}

TEST_F(FinalInlineTest, encodeConstantShiftResult) {
  auto* field = create_field_with_zero_value("LFoo;.bar:J", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
      ((const-wide v0 3)
       (const v2 32)
       (shl-long v0 v0 v2)
       (sput-wide v0 "LFoo;.bar:J")
       (return-void)))
  )"));
  auto* cls = m_cc->create();

  run({cls}, nullptr);

  EXPECT_EQ(cls->get_clinit(), nullptr);
  EXPECT_EQ(field->get_static_value()->value(), 12884901888ULL); // 3L << 32
}

TEST_F(FinalInlineTest, constructorUpdatesStaticFieldInClinit) {
  create_field_with_zero_value("LFoo;.sNextId:I", m_cc.get(),
                               ACC_PRIVATE | ACC_STATIC);
  create_field_with_zero_value("LFoo;.DEFAULT:LFoo;", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  create_field_with_zero_value("LFoo;.NUM_TYPES:I", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  auto* clinit = assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (new-instance "LFoo;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "LFoo;.<init>:()V")
        (sput-object v0 "LFoo;.DEFAULT:LFoo;")
        (sget "LFoo;.sNextId:I")
        (move-result-pseudo v1)
        (sput v1 "LFoo;.NUM_TYPES:I")
        (return-void)
      )
    )
  )");
  m_cc->add_method(clinit);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (sget "LFoo;.sNextId:I")
        (move-result-pseudo v1)
        (add-int/lit v1 v1 1)
        (sput v1 "LFoo;.sNextId:I")
        (return-void)
      )
    )
  )"));
  auto* num_types = assembler::method_from_string(R"(
    (method (public static) "LFoo;.numTypes:()I"
      (
        (sget "LFoo;.NUM_TYPES:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )");
  m_cc->add_method(num_types);
  auto* cls = m_cc->create();
  const auto original_clinit = assembler::to_s_expr(clinit->get_code());
  const auto original_reader = assembler::to_s_expr(num_types->get_code());

  run({cls}, /* xstores */ nullptr);

  ASSERT_EQ(cls->get_clinit(), clinit);
  EXPECT_EQ(assembler::to_s_expr(clinit->get_code()), original_clinit);
  EXPECT_EQ(assembler::to_s_expr(num_types->get_code()), original_reader);
}

TEST_F(FinalInlineTest, encodeTypeValues) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.set_super(type::java_lang_Object());
  auto* cls2 = cc2.create();

  auto* field =
      create_field_with_zero_value("LFoo;.bar:Ljava/lang/Class;", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (const-class "LBar;")
      (move-result-pseudo-object v0)
      (sput v0 "LFoo;.bar:Ljava/lang/Class;")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({cls, cls2});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_EQ(cls->get_clinit(), nullptr);
  EXPECT_EQ(field->get_static_value()->evtype(), DEVT_TYPE);
  EXPECT_EQ(
      dynamic_cast<DexEncodedValueType*>(field->get_static_value())->type(),
      cls2->get_type());
}

TEST_F(FinalInlineTest, encodeTypeValuesXStore) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.set_super(type::java_lang_Object());
  auto* cls2 = cc2.create();

  auto* field =
      create_field_with_zero_value("LFoo;.bar:Ljava/lang/Class;", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (const-class "LBar;")
      (move-result-pseudo-object v0)
      (sput v0 "LFoo;.bar:Ljava/lang/Class;")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto store1 = DexStore("classes");
  store1.add_classes({cls});
  auto store2 = DexStore("other_store");
  store2.add_classes({cls2});
  DexStoresVector stores{store1, store2};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_NE(cls->get_clinit(), nullptr);
  EXPECT_EQ(field->get_static_value()->evtype(), DEVT_NULL);
}

TEST_F(FinalInlineTest, fieldSetInLoop) {
  auto* field_bar = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (:loop)
      (sget "LFoo;.bar:I")
      (move-result-pseudo v0)
      (add-int/lit v0 v0 1)
      (sput v0 "LFoo;.bar:I")
      (const v1 10)
      (if-ne v0 v1 :loop)
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto original = assembler::to_s_expr(cls->get_clinit()->get_code());
  run({cls}, /* xstores */ nullptr);
  EXPECT_EQ(assembler::to_s_expr(cls->get_clinit()->get_code()), original);
  EXPECT_EQ(field_bar->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, fieldConditionallySet) {
  auto* field_bar = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  auto* field_baz = create_field_with_zero_value("LFoo;.baz:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (sget "LUnknown;.field:I")
      (move-result-pseudo v0)
      (if-eqz v0 :true)
      (const v1 1)
      (sput v1 "LFoo;.bar:I")
      (:true)
      ; bar may be 0 or 1 here
      (sget "LFoo;.bar:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.baz:I")
      (sput v1 "LFoo;.bar:I")
      ; bar is always 1 on exit
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto original = assembler::to_s_expr(cls->get_clinit()->get_code());
  run({cls}, /* xstores */ nullptr);
  EXPECT_EQ(assembler::to_s_expr(cls->get_clinit()->get_code()), original);
  EXPECT_EQ(field_bar->get_static_value()->value(), 0);
  EXPECT_EQ(field_baz->get_static_value()->value(), 0);
}

// A <clinit> call whose target is unknown may run code that reads a field
// before the <clinit> writes it, so the field keeps its <clinit>. The missing
// LibListener may declare onEvent(), so the target is unknown:
//   interface Known { default void onEvent() {} }
//   interface Listener extends LibListener, Known {}
//   class Impl implements Listener { void onEvent() { Bar.seen = Foo.y; } }
//   class Foo { static int y; static { new Impl().onEvent(); y = 5; } }
TEST_F(FinalInlineTest, unknownCalleeReadsFieldMissingSuperinterface) {
  ClassCreator listener_cc(DexType::make_type("LListener;"));
  listener_cc.set_super(type::java_lang_Object());
  listener_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  listener_cc.add_interface(DexType::make_type("LLibListener;"));
  listener_cc.add_interface(DexType::make_type("LKnown;"));
  ClassCreator known_cc(DexType::make_type("LKnown;"));
  known_cc.set_super(type::java_lang_Object());
  known_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  known_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LKnown;.onEvent:()V"
     (
      (load-param-object v0)
      (return-void)
     )
    )
  )"));
  ClassCreator impl_cc(DexType::make_type("LImpl;"));
  impl_cc.set_super(type::java_lang_Object());
  impl_cc.add_interface(DexType::make_type("LListener;"));
  impl_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LImpl;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
     )
    )
  )"));
  impl_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LImpl;.onEvent:()V"
     (
      (load-param-object v0)
      (sget "LFoo;.y:I")
      (move-result-pseudo v1)
      (sput v1 "LBar;.seen:I")
      (return-void)
     )
    )
  )"));
  ClassCreator bar_cc(DexType::make_type("LBar;"));
  bar_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.seen:I", &bar_cc);
  auto* field_y = create_field_with_zero_value("LFoo;.y:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (new-instance "LImpl;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LImpl;.<init>:()V")
      (invoke-interface (v0) "LListener;.onEvent:()V")
      (const v1 5)
      (sput v1 "LFoo;.y:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto original = assembler::to_s_expr(cls->get_clinit()->get_code());
  run({known_cc.create(), listener_cc.create(), impl_cc.create(),
       bar_cc.create(), cls},
      /* xstores */ nullptr);
  ASSERT_NE(cls->get_clinit(), nullptr);
  EXPECT_EQ(assembler::to_s_expr(cls->get_clinit()->get_code()), original);
  EXPECT_EQ(field_y->get_static_value()->value(), 0);
}

// As above, through a missing superclass that may declare m():
//   interface Known { default void m() {} }
//   class D extends LibBase implements Known {}
//   class Impl extends D { void m() { Bar.seen = Foo.y; } }
//   class Foo { static int y; static { D d = new Impl(); d.m(); y = 5; } }
TEST_F(FinalInlineTest, unknownCalleeReadsFieldMissingSuperclass) {
  ClassCreator known_cc(DexType::make_type("LKnown;"));
  known_cc.set_super(type::java_lang_Object());
  known_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  known_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LKnown;.m:()V"
     (
      (load-param-object v0)
      (return-void)
     )
    )
  )"));
  ClassCreator d_cc(DexType::make_type("LD;"));
  d_cc.set_super(DexType::make_type("LLibBase;"));
  d_cc.add_interface(DexType::make_type("LKnown;"));
  d_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LD;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LLibBase;.<init>:()V")
      (return-void)
     )
    )
  )"));
  ClassCreator impl_cc(DexType::make_type("LImpl;"));
  impl_cc.set_super(DexType::make_type("LD;"));
  impl_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LImpl;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LD;.<init>:()V")
      (return-void)
     )
    )
  )"));
  impl_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LImpl;.m:()V"
     (
      (load-param-object v0)
      (sget "LFoo;.y:I")
      (move-result-pseudo v1)
      (sput v1 "LBar;.seen:I")
      (return-void)
     )
    )
  )"));
  ClassCreator bar_cc(DexType::make_type("LBar;"));
  bar_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.seen:I", &bar_cc);
  auto* field_y = create_field_with_zero_value("LFoo;.y:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (new-instance "LImpl;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LImpl;.<init>:()V")
      (invoke-virtual (v0) "LD;.m:()V")
      (const v1 5)
      (sput v1 "LFoo;.y:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto original = assembler::to_s_expr(cls->get_clinit()->get_code());
  run({known_cc.create(), d_cc.create(), impl_cc.create(), bar_cc.create(),
       cls},
      /* xstores */ nullptr);
  ASSERT_NE(cls->get_clinit(), nullptr);
  EXPECT_EQ(assembler::to_s_expr(cls->get_clinit()->get_code()), original);
  EXPECT_EQ(field_y->get_static_value()->value(), 0);
}

// Exercises L02: Redex assumes that a method of a class that
// is not part of the app runs no app code, but a call of one may dispatch to
// an override in the app:
//   enum Mode {
//     FAST { public String toString() { Bar.seen = Foo.x; return "fast"; } }
//   }
//   class Foo {
//     static int x;
//     static { Mode.FAST.toString(); x = 5; } // the override reads 0
//   }
// `Mode.toString` resolves to `Enum.toString`, of a class that is not part of
// the app.
TEST_F(FinalInlineTest, fieldReadByOverrideInTheAppNotEncoded) {
  create_enum();

  ClassCreator mode_cc(DexType::make_type("LMode;"));
  mode_cc.set_super(type::java_lang_Enum());
  mode_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT | ACC_ENUM);
  mode_cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LMode;.<init>:(Ljava/lang/String;I)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
      (return-void)
     )
    )
  )"));
  ClassCreator fast_cc(DexType::make_type("LMode$1;"));
  fast_cc.set_super(DexType::make_type("LMode;"));
  fast_cc.set_access(ACC_FINAL | ACC_ENUM);
  fast_cc.add_method(assembler::method_from_string(R"(
    (method (constructor) "LMode$1;.<init>:()V"
     (
      (load-param-object v0)
      (const-string "FAST")
      (move-result-pseudo-object v1)
      (const v2 0)
      (invoke-direct (v0 v1 v2) "LMode;.<init>:(Ljava/lang/String;I)V")
      (return-void)
     )
    )
  )"));
  fast_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LMode$1;.toString:()Ljava/lang/String;"
     (
      (load-param-object v0)
      (sget "LFoo;.x:I")
      (move-result-pseudo v1)
      (sput v1 "LBar;.seen:I")
      (const-string "fast")
      (move-result-pseudo-object v1)
      (return-object v1)
     )
    )
  )"));
  ClassCreator bar_cc(DexType::make_type("LBar;"));
  bar_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.seen:I", &bar_cc);

  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (new-instance "LMode$1;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LMode$1;.<init>:()V")
      (invoke-virtual (v0) "LMode;.toString:()Ljava/lang/String;")
      (const v1 5)
      (sput v1 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  run({mode_cc.create(), fast_cc.create(), bar_cc.create(), cls},
      /* xstores */ nullptr);
  ASSERT_NE(cls->get_clinit(), nullptr);
  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// A call of `Enum.toString` on an app enum runs no app code when no class of
// that enum overrides it:
//   enum Mode { FAST {} }
//   class Foo {
//     static int x;
//     static { Mode.FAST.toString(); x = 5; }
//   }
// A `Mode` is a `Mode` or a `Mode$1`, and neither overrides `toString`, so
// `x` is encoded.
TEST_F(FinalInlineTest, fieldWrittenAfterEnumToStringOfAppEnumEncoded) {
  create_enum();
  ClassCreator mode_cc(DexType::make_type("LMode;"));
  mode_cc.set_super(type::java_lang_Enum());
  mode_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT | ACC_ENUM);
  mode_cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LMode;.<init>:(Ljava/lang/String;I)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
      (return-void)
     )
    )
  )"));
  ClassCreator fast_cc(DexType::make_type("LMode$1;"));
  fast_cc.set_super(DexType::make_type("LMode;"));
  fast_cc.set_access(ACC_FINAL | ACC_ENUM);
  fast_cc.add_method(assembler::method_from_string(R"(
    (method (constructor) "LMode$1;.<init>:()V"
     (
      (load-param-object v0)
      (const-string "FAST")
      (move-result-pseudo-object v1)
      (const v2 0)
      (invoke-direct (v0 v1 v2) "LMode;.<init>:(Ljava/lang/String;I)V")
      (return-void)
     )
    )
  )"));

  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (new-instance "LMode$1;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LMode$1;.<init>:()V")
      (invoke-virtual (v0) "LMode;.toString:()Ljava/lang/String;")
      (const v1 5)
      (sput v1 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  run({mode_cc.create(), fast_cc.create(), cls}, /* xstores */ nullptr);
  EXPECT_EQ(field_x->get_static_value()->value(), 5);
}

// A virtual call of a method that nothing can override, here one of the final
// class `StringBuilder`, which is not part of the app, runs no app code:
//   class Foo {
//     static int x;
//     static { new StringBuilder().toString(); x = 5; }
//   }
TEST_F(FinalInlineTest, fieldWrittenAfterCallOnExternalFinalClassEncoded) {
  ClassCreator builder_cc(DexType::make_type("Ljava/lang/StringBuilder;"));
  builder_cc.set_super(type::java_lang_Object());
  builder_cc.set_access(ACC_PUBLIC | ACC_FINAL);
  builder_cc.set_external();
  auto* builder_init = dynamic_cast<DexMethod*>(
      DexMethod::make_method("Ljava/lang/StringBuilder;.<init>:()V"));
  builder_init->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
  builder_init->set_external();
  builder_cc.add_method(builder_init);
  auto* builder_to_string = dynamic_cast<DexMethod*>(DexMethod::make_method(
      "Ljava/lang/StringBuilder;.toString:()Ljava/lang/String;"));
  builder_to_string->set_access(ACC_PUBLIC);
  builder_to_string->set_virtual(true);
  builder_to_string->set_external();
  builder_cc.add_method(builder_to_string);
  builder_cc.create();

  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (new-instance "Ljava/lang/StringBuilder;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "Ljava/lang/StringBuilder;.<init>:()V")
      (invoke-virtual (v0) "Ljava/lang/StringBuilder;.toString:()Ljava/lang/String;")
      (const v1 5)
      (sput v1 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);
  EXPECT_EQ(field_x->get_static_value()->value(), 5);
}

// Exercises L02: Redex assumes that a method of a class that is not part of the
// app runs no app code, so app code that one runs may see the value the class
// initializer writes after the call. `MODE` is a static final field, whose
// reads elsewhere FinalInline replaces by the value it encodes:
//   class ByMode implements Comparator<String> {
//     public int compare(String a, String b) { return Foo.MODE; }
//   }
//   class Foo {
//     static final int MODE;
//     static {
//       List<String> list = Arrays.asList("b", "a");
//       Collections.sort(list, new ByMode());
//       MODE = 5;
//     }
//   }
// So `MODE` is encoded as 5, and the read in `ByMode.compare` is replaced by
// 5, although Java requires it to read 0.
TEST_F(FinalInlineTest, staticFinalReadByCallbackFromExternalMethodFolded) {
  auto* by_mode = create_by_mode();

  auto* field_mode = create_field_with_zero_value(
      "LFoo;.MODE:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (const v0 2)
      (new-array v0 "[Ljava/lang/String;")
      (move-result-pseudo-object v0)
      (const v3 0)
      (const-string "b")
      (move-result-pseudo-object v4)
      (aput-object v4 v0 v3)
      (const v3 1)
      (const-string "a")
      (move-result-pseudo-object v4)
      (aput-object v4 v0 v3)
      (invoke-static (v0) "Ljava/util/Arrays;.asList:([Ljava/lang/Object;)Ljava/util/List;")
      (move-result-object v0)
      (new-instance "LByMode;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LByMode;.<init>:()V")
      (invoke-static (v0 v1) "Ljava/util/Collections;.sort:(Ljava/util/List;Ljava/util/Comparator;)V")
      (const v2 5)
      (sput v2 "LFoo;.MODE:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  run({by_mode, cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_mode->get_static_value()->value(), 5);
  auto* compare = DexMethod::get_method(
                      "LByMode;.compare:(Ljava/lang/Object;Ljava/lang/"
                      "Object;)I")
                      ->as_def();
  bool reads_mode = false;
  for (const auto& mie : InstructionIterable(compare->get_code())) {
    reads_mode = reads_mode || (opcode::is_an_sget(mie.insn->opcode()) &&
                                mie.insn->get_field() == field_mode);
  }
  EXPECT_FALSE(reads_mode);
}

TEST_F(FinalInlineTest, dominatedSget) {
  auto* field_bar = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  auto* field_baz = create_field_with_zero_value("LFoo;.baz:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "LFoo;.bar:I")
      (sget "LFoo;.bar:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.baz:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  // This could be further optimized to remove the sput to the field bar. This
  // test illustrates that we are being overly conservative if a field is
  // ever read in its <clinit>. In practice though this rarely occurs.
  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (sput v0 "LFoo;.bar:I")
      (return-void)
    )
  )");

  auto original = assembler::to_s_expr(cls->get_clinit()->get_code());
  run({cls}, /* xstores */ nullptr);
  EXPECT_CODE_EQ(cls->get_clinit()->get_code(), expected.get());
  EXPECT_EQ(field_bar->get_static_value()->value(), 0);
  EXPECT_EQ(field_baz->get_static_value()->value(), 1);
}

TEST_F(FinalInlineTest, ReplaceSgetAddInitClass) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.set_super(type::java_lang_Object());
  cc2.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.<clinit>:()V"
     (
      (invoke-static () "Lunknown;.unknown:()V")
      (return-void)
     )
    )
  )"));
  auto* field = create_field_with_zero_value(
      "LBar;.bar:I", &cc2, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  auto* cls2 = cc2.create();

  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.getbar:()I"
     (
      (sget "LBar;.bar:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({cls, cls2});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores, /* create_init_class_insns */ true);

  auto expected = assembler::ircode_from_string(R"(
    (
      (init-class "LBar;")
      (const v0 0)
      (return v0)
    )
  )");
  EXPECT_EQ(cls->get_all_methods().size(), 1);
  EXPECT_CODE_EQ(cls->get_all_methods()[0]->get_code(), expected.get());
  EXPECT_EQ(field->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, ReplaceSgetNoInitClass) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.set_super(type::java_lang_Object());
  cc2.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.<clinit>:()V"
     (
      (return-void)
     )
    )
  )"));
  auto* field = create_field_with_zero_value(
      "LBar;.bar:I", &cc2, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  auto* cls2 = cc2.create();

  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.getbar:()I"
     (
      (sget "LBar;.bar:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({cls, cls2});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores, /* create_init_class_insns */ true);

  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (return v0)
    )
  )");
  EXPECT_EQ(cls->get_all_methods().size(), 1);
  EXPECT_CODE_EQ(cls->get_all_methods()[0]->get_code(), expected.get());
  EXPECT_EQ(field->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, dominatedSgetRConst) {
  auto* field_bar = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  auto* field_baz = create_field_with_zero_value("LFoo;.baz:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (r-const v0 2131230721)
      (sput v0 "LFoo;.bar:I")
      (sget "LFoo;.bar:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.baz:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  // Unlike with regular const instructions, we can't remove the sput to these
  // fields since they would lose their resource ID properties
  auto expected = assembler::ircode_from_string(R"(
    (
      (r-const v0 2131230721)
      (sput v0 "LFoo;.bar:I")
      (r-const v0 2131230721)
      (sput v0 "LFoo;.baz:I")
      (return-void)
    )
  )");

  run({cls}, /* xstores */ nullptr);
  EXPECT_CODE_EQ(cls->get_clinit()->get_code(), expected.get());
  EXPECT_EQ(field_bar->get_static_value()->value(), 0);
  EXPECT_EQ(field_baz->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, encodeRConst) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.go:()I"
     (
      (sget "LFoo;.app_name:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )"));
  cc2.set_super(type::java_lang_Object());
  auto* bar = cc2.create();

  create_field_with_zero_value("LFoo;.app_name:I", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (r-const v0 2131230721)
      (sput v0 "LFoo;.app_name:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({foo, bar});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  auto expected = assembler::ircode_from_string(R"(
    (
      (r-const v0 2131230721)
      (return v0)
    )
  )");
  EXPECT_EQ(bar->get_all_methods().size(), 1);
  EXPECT_CODE_EQ(bar->get_all_methods()[0]->get_code(), expected.get());
}

// Exercises L18.
TEST_F(FinalInlineTest, rConstInstanceFieldInlining) {
  // Create a class with a final instance field
  auto* field = dynamic_cast<DexField*>(DexField::make_field("LFoo;.resId:I"));
  field->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(field);

  // Constructor stores an r-const value into the instance field
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (r-const v1 2131230721)
      (iput v1 v0 "LFoo;.resId:I")
      (return-void)
     )
    )
  )"));

  // Reader method that gets the field
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getResId:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.resId:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({cls});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  // The iget should be replaced with r-const
  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (r-const v0 2131230721)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

// `LFoo;.<clinit>` calls a method on null, so it never completes normally and
// `X` never holds a value. `LBar;.<clinit>` sets `y` to 1, or reads `X` in a
// try block whose handler sets `y` to 2. The read throws, so `y` can be 2, and
// reads of it must not fold to 1.
TEST_F(FinalInlineTest,
       handlerOfReadOfFieldThatNeverHoldsAValueStaysReachable) {
  create_field_with_zero_value("LFoo;.X:I", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (const v0 0)
        (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
        (return-void)
      )
    )
  )"));
  auto* foo = m_cc->create();

  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.y:I", &bar_creator,
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBar;.<clinit>:()V"
      (
        (sget "LUnknown;.field:I")
        (move-result-pseudo v0)
        (if-eqz v0 :read)
        (const v1 1)
        (sput v1 "LBar;.y:I")
        (return-void)
        (:read)
        (.try_start a)
        (sget "LFoo;.X:I")
        (move-result-pseudo v0)
        (.try_end a)
        (sput v0 "LBar;.y:I")
        (return-void)
        (.catch (a))
        (const v1 2)
        (sput v1 "LBar;.y:I")
        (return-void)
      )
    )
  )"));
  auto* read = assembler::method_from_string(R"(
    (method (public static) "LBar;.read:()I"
      (
        (sget "LBar;.y:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )");
  bar_creator.add_method(read);
  auto* bar = bar_creator.create();
  const auto original_read = assembler::to_s_expr(read->get_code());

  run({foo, bar}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original_read);
}

TEST_F(FinalInlineTest, writeToOwnFieldOfOtherObjectBlocksInference) {
  m_cc->add_field(DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC));
  // Java: Foo(Holder h) { h.foo.x = 1; }
  // The store goes to another Foo, so a new Foo's x stays 0.
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LHolder;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (iget-object v1 "LHolder;.foo:LFoo;")
      (move-result-pseudo-object v2)
      (const v3 1)
      (iput v3 v2 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(reader->get_code()));

  run({cls}, nullptr);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, writeThroughRegisterThatMayBeThisBlocksInference) {
  m_cc->add_field(DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC));
  // Java: Foo(Holder h, boolean b) { Foo f = b ? this : h.foo; f.x = 1; }
  // With b false this.x stays 0, so getX() must not be folded to 1.
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LHolder;Z)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (move-object v3 v0)
      (if-nez v2 :join)
      (iget-object v1 "LHolder;.foo:LFoo;")
      (move-result-pseudo-object v3)
      (:join)
      (const v4 1)
      (iput v4 v3 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(reader->get_code()));

  run({cls}, nullptr);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

// A method handle call that receives the object under construction can read
// its fields before the constructor sets them, so they keep their stores.
TEST_F(FinalInlineTest, instanceFieldReadThroughMethodHandleInConstructor) {
  auto* field = dynamic_cast<DexField*>(DexField::make_field("LFoo;.x:I"));
  field->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(field);
  create_field_with_zero_value("LFoo;.LOG:Ljava/lang/invoke/MethodHandle;",
                               m_cc.get());

  // Foo() throws Throwable { LOG.invokeExact(this); x = 5; }
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (sget-object "LFoo;.LOG:Ljava/lang/invoke/MethodHandle;")
      (move-result-pseudo-object v1)
      (invoke-polymorphic (v1 v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LFoo;)V")
      (const v2 5)
      (iput v2 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));

  // A read of x, as in what LOG calls.
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected = std::make_unique<IRCode>(*reader->get_code());

  auto store = DexStore("store");
  store.add_classes({cls});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

// The same holds for a call site, here reached from a method the constructor
// calls on the object.
TEST_F(FinalInlineTest, instanceFieldReadThroughCallSiteInCallee) {
  auto* field = dynamic_cast<DexField*>(DexField::make_field("LFoo;.x:I"));
  field->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(field);

  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-direct (v0) "LFoo;.log:()V")
      (const v1 5)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));

  // Tool-generated: log() passes `this` to an invoke-custom.
  auto* log = assembler::method_from_string(R"(
    (method (private) "LFoo;.log:()V"
     (
      (load-param-object v0)
      (invoke-static (v0) "LFoo;.placeholder:(LFoo;)V")
      (return-void)
     )
    )
  )");
  redex::make_invoke_custom(log->get_code(), "log", "(LFoo;)V");
  m_cc->add_method(log);

  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected = std::make_unique<IRCode>(*reader->get_code());

  auto store = DexStore("store");
  store.add_classes({cls});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, calleeExcludedFromOptimizationBlocksInference) {
  // Java:
  //   class Sdk { static void observe(Foo f) {} }
  //   class Foo {
  //     final int count;
  //     Foo() { Sdk.observe(this); count = 7; }
  //     static int getCount(Foo f) { return f.count; }
  //   }
  // Sdk.observe is excluded from optimization: the code that runs may differ
  // from the code in the input, and may call getCount(this) before count is
  // written, which returns 0.
  ClassCreator sdk_cc(DexType::make_type("LSdk;"));
  sdk_cc.set_super(type::java_lang_Object());
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LSdk;.observe:(LFoo;)V"
     (
      (load-param-object v0)
      (return-void)
     )
    )
  )");
  observe->rstate.set_no_optimizations();
  sdk_cc.add_method(observe);
  auto* sdk = sdk_cc.create();

  auto* count = DexField::make_field("LFoo;.count:I")
                    ->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(count);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-static (v0) "LSdk;.observe:(LFoo;)V")
      (const v1 7)
      (iput v1 v0 "LFoo;.count:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getCount:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.count:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected = std::make_unique<IRCode>(*reader->get_code());

  run({sdk, cls}, nullptr);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

class FinalInlinePutHandleTest : public FinalInlineTest,
                                 public ::testing::WithParamInterface<bool> {};

// Tool-generated: set() writes Foo.x through an instance-put method handle, so
// Foo.x is not always the 5 that the constructor writes. The handle is either
// loaded in set() or loaded in the constructor and passed to set() through a
// field.
TEST_P(FinalInlinePutHandleTest, instanceFieldWrittenThroughPutHandle) {
  const bool handle_in_constructor = GetParam();
  auto* field = dynamic_cast<DexField*>(DexField::make_field("LFoo;.x:I"));
  field->make_concrete(ACC_PUBLIC);
  m_cc->add_field(field);
  create_field_with_zero_value("LFoo;.h:Ljava/lang/invoke/MethodHandle;",
                               m_cc.get());

  const std::string load_handle = R"(
      (const-method-handle instance-put "LFoo;.x:I")
      (move-result-pseudo-object v2)
  )";
  m_cc->add_method(assembler::method_from_string(
      R"((method (public constructor) "LFoo;.<init>:()V" (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
  )" +
      (handle_in_constructor
           ? load_handle +
                 R"((sput-object v2 "LFoo;.h:Ljava/lang/invoke/MethodHandle;"))"
           : std::string()) +
      R"(
      (const v1 5)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
    ))
  )"));

  m_cc->add_method(assembler::method_from_string(
      R"((method (public static) "LFoo;.set:(LFoo;)V" (
      (load-param-object v0)
  )" +
      (handle_in_constructor
           ? std::string(
                 R"((sget-object "LFoo;.h:Ljava/lang/invoke/MethodHandle;"))"
                 R"((move-result-pseudo-object v2))")
           : load_handle) +
      R"(
      (const v1 7)
      (invoke-polymorphic (v2 v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LFoo;I)V")
      (return-void)
    ))
  )"));

  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected = std::make_unique<IRCode>(*reader->get_code());

  auto store = DexStore("store");
  store.add_classes({cls});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

INSTANTIATE_TEST_SUITE_P(HandleLocation,
                         FinalInlinePutHandleTest,
                         ::testing::Bool(),
                         [](const ::testing::TestParamInfo<bool>& info) {
                           return info.param ? "HandleInConstructor"
                                             : "HandleInSetter";
                         });

// Tool-generated: set() writes through an instance-put method handle of
// LChild;.x, which ART resolves to the instance field Foo.x, past the static
// field Child.x. So Foo.x is not always the 5 that the constructor writes.
TEST_F(FinalInlineTest, inheritedInstanceFieldWrittenThroughPutHandle) {
  auto* field = dynamic_cast<DexField*>(DexField::make_field("LFoo;.x:I"));
  field->make_concrete(ACC_PUBLIC);
  m_cc->add_field(field);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 5)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected = std::make_unique<IRCode>(*reader->get_code());

  ClassCreator child_creator(DexType::make_type("LChild;"));
  child_creator.set_super(cls->get_type());
  create_field_with_zero_value("LChild;.x:I", &child_creator);
  child_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LChild;.set:(LChild;)V"
     (
      (load-param-object v0)
      (const-method-handle instance-put "LChild;.x:I")
      (move-result-pseudo-object v2)
      (const v1 7)
      (invoke-polymorphic (v2 v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LChild;I)V")
      (return-void)
     )
    )
  )"));
  auto* child_cls = child_creator.create();

  auto store = DexStore("store");
  store.add_classes({cls, child_cls});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

// Tool-generated: Bar, which is not among the classes whose initializers are
// simplified, writes 7 to Foo.x through a static-put method handle when
// Foo.<clinit> calls Bar.set(), so Foo.y is not the 5 that Foo.<clinit> wrote
// to Foo.x before that call.
TEST_F(FinalInlineTest, putHandleOutsideSimplifiedClassesWritesField) {
  for (const auto* name : {"LFoo;.x:I", "LFoo;.y:I"}) {
    create_field_with_zero_value(name, m_cc.get(), ACC_PUBLIC | ACC_STATIC);
  }
  auto* clinit = assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (const v0 5)
      (sput v0 "LFoo;.x:I")
      (invoke-static () "LBar;.set:()V")
      (sget "LFoo;.x:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.y:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(clinit);
  auto* cls = m_cc->create();
  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.set:()V"
     (
      (const-method-handle static-put "LFoo;.x:I")
      (move-result-pseudo-object v0)
      (const v1 7)
      (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(I)V")
      (return-void)
     )
    )
  )"));
  const Scope scope{cls, bar_creator.create()};
  auto expected = std::make_unique<IRCode>(*clinit->get_code());
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  constant_propagation::NullCheckMethods null_check_methods;
  size_t deleted_methods = 0;

  final_inline::analyze_and_simplify_clinits(
      Scope{cls}, init_classes_with_side_effects, /* xstores */ nullptr,
      /* blocklist_types */ {}, /* allowed_opaque_callee_names */ {},
      null_check_methods, *method_override_graph::build_graph(scope),
      method::gather_method_handle_pins(scope),
      init_deps::reverse_tsort_by_clinit_deps(Scope{cls}), &deleted_methods);

  walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
  EXPECT_EQ(deleted_methods, 0);
  EXPECT_CODE_EQ(clinit->get_code(), expected.get());
}

// Defensive (ART rejects a method handle as a static field initial value):
// the static value of Bar.h, not an instruction, holds an instance-put method
// handle of Foo.x, and set() runs it, so Foo.x is not always the 5 that the
// constructor writes.
TEST_F(FinalInlineTest, instanceFieldWrittenThroughPutHandleOfStaticValue) {
  auto* field = dynamic_cast<DexField*>(DexField::make_field("LFoo;.x:I"));
  field->make_concrete(ACC_PUBLIC);
  m_cc->add_field(field);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 5)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.set:(LFoo;)V"
     (
      (load-param-object v0)
      (sget-object "LBar;.h:Ljava/lang/invoke/MethodHandle;")
      (move-result-pseudo-object v2)
      (const v1 7)
      (invoke-polymorphic (v2 v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LFoo;I)V")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();
  auto expected = std::make_unique<IRCode>(*reader->get_code());

  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  bar_creator.add_field(
      DexField::make_field("LBar;.h:Ljava/lang/invoke/MethodHandle;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::make_unique<DexEncodedValueMethodHandle>(
                  redex::make_method_handle(METHOD_HANDLE_TYPE_INSTANCE_PUT,
                                            "LFoo;.x:I"))));
  auto* bar_cls = bar_creator.create();

  auto store = DexStore("store");
  store.add_classes({cls, bar_cls});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

namespace {

// Whether the code of `method` still writes `field`.
bool writes_field(DexMethod* method, const DexField* field) {
  bool writes = false;
  cfg_adapter::iterate(method->get_code(), [&](MethodItemEntry& mie) {
    writes = writes || (opcode::is_an_sput(mie.insn->opcode()) &&
                        mie.insn->get_field() == field);
    return cfg_adapter::LOOP_CONTINUE;
  });
  return writes;
}

} // namespace

// How <clinit> reads Foo.x before it writes 5 to it.
enum class ClinitRead {
  // Tool-generated: invoke-polymorphic of a handle from another class.
  InvokePolymorphic,
  // Tool-generated: invoke-custom of a call site.
  InvokeCustom,
  // Tool-generated: a static-get handle of Foo.x, called by the library.
  FieldHandleCalledByLibrary,
  // Tool-generated: a handle of readX(), called by the library.
  MethodHandleCalledByLibrary,
};

class FinalInlineClinitReadTest
    : public FinalInlineTest,
      public ::testing::WithParamInterface<ClinitRead> {};

// The read sees 0, so Foo.x must keep its zero encoded value and the write.
TEST_P(FinalInlineClinitReadTest, fieldReadBeforeWriteIsNotEncoded) {
  auto* field = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.readX:()I"
     (
      (sget "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )"));

  std::string read;
  switch (GetParam()) {
  case ClinitRead::InvokePolymorphic:
    read = R"(
      (sget-object "LBar;.h:Ljava/lang/invoke/MethodHandle;")
      (move-result-pseudo-object v0)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()I")
    )";
    break;
  case ClinitRead::InvokeCustom:
    read = R"((invoke-static () "LFoo;.placeholder:()I"))";
    break;
  case ClinitRead::FieldHandleCalledByLibrary:
  case ClinitRead::MethodHandleCalledByLibrary:
    read =
        std::string(
            GetParam() == ClinitRead::FieldHandleCalledByLibrary
                ? R"((const-method-handle static-get "LFoo;.x:I"))"
                : R"((const-method-handle invoke-static "LFoo;.readX:()I"))") +
        R"(
      (move-result-pseudo-object v0)
      (const v1 0)
      (new-array v1 "[Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeWithArguments:([Ljava/lang/Object;)Ljava/lang/Object;")
    )";
    break;
  }
  auto* clinit = assembler::method_from_string(
      R"((method (public static) "LFoo;.<clinit>:()V" ()" + read + R"(
      (const v2 5)
      (sput v2 "LFoo;.x:I")
      (return-void)
    ))
  )");
  if (GetParam() == ClinitRead::InvokeCustom) {
    redex::make_invoke_custom(clinit->get_code(), "readX", "()I");
  }
  m_cc->add_method(clinit);
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(field->get_static_value()->value(), 0);
  ASSERT_EQ(cls->get_clinit(), clinit);
  EXPECT_TRUE(writes_field(clinit, field));
}

INSTANTIATE_TEST_SUITE_P(
    ReadKind,
    FinalInlineClinitReadTest,
    ::testing::Values(ClinitRead::InvokePolymorphic,
                      ClinitRead::InvokeCustom,
                      ClinitRead::FieldHandleCalledByLibrary,
                      ClinitRead::MethodHandleCalledByLibrary),
    [](const ::testing::TestParamInfo<ClinitRead>& info) {
      switch (info.param) {
      case ClinitRead::InvokePolymorphic:
        return "InvokePolymorphic";
      case ClinitRead::InvokeCustom:
        return "InvokeCustom";
      case ClinitRead::FieldHandleCalledByLibrary:
        return "FieldHandleCalledByLibrary";
      case ClinitRead::MethodHandleCalledByLibrary:
        return "MethodHandleCalledByLibrary";
      }
      return "Unknown";
    });

// Tool-generated: Base.<clinit> reads through a static-get method handle of
// LChild;.x, called by the library, before it writes 5 to Base.x. ART resolves
// the handle to the static Base.x, past the instance field Child.x, so the read
// sees 0 and Base.x must keep its zero encoded value and the write.
TEST_F(FinalInlineTest,
       inheritedFieldReadThroughHandleBeforeWriteIsNotEncoded) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  auto* base_x = create_field_with_zero_value("LBase;.x:I", &base_creator);
  auto* clinit = assembler::method_from_string(R"(
    (method (public static) "LBase;.<clinit>:()V"
     (
      (const-method-handle static-get "LChild;.x:I")
      (move-result-pseudo-object v0)
      (const v1 0)
      (new-array v1 "[Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeWithArguments:([Ljava/lang/Object;)Ljava/lang/Object;")
      (const v2 5)
      (sput v2 "LBase;.x:I")
      (return-void)
     )
    )
  )");
  base_creator.add_method(clinit);
  auto* base_cls = base_creator.create();

  ClassCreator child_creator(DexType::make_type("LChild;"));
  child_creator.set_super(base_cls->get_type());
  child_creator.add_field(
      DexField::make_field("LChild;.x:I")->make_concrete(ACC_PUBLIC));
  auto* child_cls = child_creator.create();

  run({base_cls, child_cls}, /* xstores */ nullptr);

  EXPECT_EQ(base_x->get_static_value()->value(), 0);
  ASSERT_EQ(base_cls->get_clinit(), clinit);
  EXPECT_TRUE(writes_field(clinit, base_x));
}

// Tool-generated: Sub.<clinit> loads an invoke-direct method handle of
// `LBase;.m`. In `LSub;`, whose superclass `LMid;` overrides `m`, the handle
// runs `LMid;.m` on Android 9, which reads Sub.x before <clinit> writes 5 to
// it, so Sub.x must keep its zero encoded value and the write.
TEST_F(FinalInlineTest,
       fieldReadByMethodThatInvokeDirectHandleCanRunIsNotEncoded) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LBase;.m:()I"
     ((load-param-object v0) (const v1 0) (return v1)))
  )"));
  auto* base_cls = base_creator.create();
  ClassCreator mid_creator(DexType::make_type("LMid;"));
  mid_creator.set_super(base_cls->get_type());
  mid_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LMid;.m:()I"
     (
      (load-param-object v0)
      (sget "LSub;.x:I")
      (move-result-pseudo v1)
      (return v1)
     )
    )
  )"));
  auto* mid_cls = mid_creator.create();
  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(mid_cls->get_type());
  auto* field = create_field_with_zero_value("LSub;.x:I", &sub_creator);
  auto* clinit = assembler::method_from_string(R"(
    (method (public static) "LSub;.<clinit>:()V"
     (
      (const-method-handle invoke-direct "LBase;.m:()I")
      (move-result-pseudo-object v0)
      (sput-object v0 "LSub;.h:Ljava/lang/invoke/MethodHandle;")
      (const v2 5)
      (sput v2 "LSub;.x:I")
      (return-void)
     )
    )
  )");
  sub_creator.add_method(clinit);
  create_field_with_zero_value("LSub;.h:Ljava/lang/invoke/MethodHandle;",
                               &sub_creator);
  auto* sub_cls = sub_creator.create();

  run({base_cls, mid_cls, sub_cls}, /* xstores */ nullptr);

  EXPECT_EQ(field->get_static_value()->value(), 0);
  ASSERT_EQ(sub_cls->get_clinit(), clinit);
  EXPECT_TRUE(writes_field(clinit, field));
}

// Tool-generated: Foo.<clinit> loads a static-get method handle of Foo.x that
// Bar holds and runs it through the library's
// MethodHandle.invokeWithArguments before it writes 5 to Foo.x. The read sees
// 0, so Foo.x must keep its zero encoded value and the write.
TEST_F(FinalInlineTest, fieldReadThroughHandleFromElsewhereIsNotEncoded) {
  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.h:Ljava/lang/invoke/MethodHandle;",
                               &bar_creator);
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.<clinit>:()V"
     (
      (const-method-handle static-get "LFoo;.x:I")
      (move-result-pseudo-object v0)
      (sput-object v0 "LBar;.h:Ljava/lang/invoke/MethodHandle;")
      (return-void)
     )
    )
  )"));
  auto* bar_cls = bar_creator.create();

  auto* field = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  auto* clinit = assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (sget-object "LBar;.h:Ljava/lang/invoke/MethodHandle;")
      (move-result-pseudo-object v0)
      (const v1 0)
      (new-array v1 "[Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeWithArguments:([Ljava/lang/Object;)Ljava/lang/Object;")
      (const v2 5)
      (sput v2 "LFoo;.x:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(clinit);
  auto* cls = m_cc->create();

  run({bar_cls, cls}, /* xstores */ nullptr);

  EXPECT_EQ(field->get_static_value()->value(), 0);
  ASSERT_EQ(cls->get_clinit(), clinit);
  EXPECT_TRUE(writes_field(clinit, field));
}

// A class initializer that calls a method handle of a static method
// initializes the method's class, as an invoke-static would. Here that class
// reads a field of the class under initialization, which still holds its
// default value, so the initializers form a cycle and neither is folded.
TEST_F(FinalInlineTest, clinitCycleThroughMethodHandle) {
  auto* x = create_field_with_zero_value("LFoo;.X:I", m_cc.get(),
                                         ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  // Tool-generated: static { TOUCH_BAR.invokeExact(); X = 5; }
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (const-method-handle invoke-static "LBar;.touch:()V")
      (move-result-pseudo-object v0)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
      (const v1 5)
      (sput v1 "LFoo;.X:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  auto* y = create_field_with_zero_value("LBar;.Y:I", &bar_creator,
                                         ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  // static { Y = Foo.X; }, which reads 0 when Foo's initializer runs first.
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBar;.<clinit>:()V"
     (
      (sget "LFoo;.X:I")
      (move-result-pseudo v0)
      (sput v0 "LBar;.Y:I")
      (return-void)
     )
    )
  )"));
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.touch:()V"
     (
      (return-void)
     )
    )
  )"));
  auto* bar = bar_creator.create();

  auto store = DexStore("store");
  store.add_classes({foo, bar});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_NE(bar->get_clinit(), nullptr);
  EXPECT_EQ(y->get_static_value()->value(), 0);
  EXPECT_EQ(x->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, passingThisToConstructorOfSameClassBlocksInference) {
  add_instance_field("LFoo;.x:I");
  // Java:
  //   Foo(Object o) {
  //     if (o == null) { new Foo(this); } else { observe(o); }
  //     x = 1;
  //   }
  //   static void observe(Object o) { Log.v(((Foo) o).x); }
  // `new Foo(null)` makes the inner Foo observe the outer one, whose x is still
  // 0. Constructors of the class itself were never checked, so the read in
  // observe() was folded to 1.
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (if-nez v1 :else)
      (new-instance "LFoo;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2 v0) "LFoo;.<init>:(Ljava/lang/Object;)V")
      (goto :join)
      (:else)
      (invoke-static (v1) "LFoo;.observe:(Ljava/lang/Object;)V")
      (:join)
      (const v3 1)
      (iput v3 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LFoo;.observe:(Ljava/lang/Object;)V"
     (
      (load-param-object v0)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (iget v1 "LFoo;.x:I")
      (move-result-pseudo v2)
      (invoke-static (v2) "LLog;.v:(I)V")
      (return-void)
     )
    )
  )");
  m_cc->add_method(observe);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(observe->get_code()));

  run({cls}, nullptr);

  EXPECT_CODE_EQ(observe->get_code(), expected.get());
}

TEST_F(FinalInlineTest, passingThisToConstructorOfSuperclassBlocksInference) {
  // Java:
  //   class Base { Base(Object o) { if (o != null) Foo.observe(o); } }
  //   class Foo extends Base {
  //     int x;
  //     Foo() { super(null); new Base(this); x = 1; }
  //     static void observe(Object o) { Log.v(((Foo) o).x); }
  //   }
  // `new Base(this)` observes this Foo while its x is still 0. Constructors of
  // a superclass were never checked, so the read was folded to 1.
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:(Ljava/lang/Object;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (if-eqz v1 :done)
      (invoke-static (v1) "LFoo;.observe:(Ljava/lang/Object;)V")
      (:done)
      (return-void)
     )
    )
  )"));
  auto* base = base_creator.create();

  m_cc->set_super(base->get_type());
  add_instance_field("LFoo;.x:I");
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (const v1 0)
      (invoke-direct (v0 v1) "LBase;.<init>:(Ljava/lang/Object;)V")
      (new-instance "LBase;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2 v0) "LBase;.<init>:(Ljava/lang/Object;)V")
      (const v3 1)
      (iput v3 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LFoo;.observe:(Ljava/lang/Object;)V"
     (
      (load-param-object v0)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (iget v1 "LFoo;.x:I")
      (move-result-pseudo v2)
      (invoke-static (v2) "LLog;.v:(I)V")
      (return-void)
     )
    )
  )");
  m_cc->add_method(observe);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(observe->get_code()));

  run({base, cls}, nullptr);

  EXPECT_CODE_EQ(observe->get_code(), expected.get());
}

TEST_F(FinalInlineTest, superclassConstructorPassingThisOnBlocksInference) {
  // Java:
  //   class Base { Base() { Foo.observe(this); } }
  //   class Foo extends Base {
  //     int x;
  //     Foo() { super(); x = 1; }
  //     static void observe(Object o) { Log.v(((Foo) o).x); }
  //   }
  // observe() runs before x is written and logs 0. The superclass constructor
  // was never checked, so its read was folded to 1.
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-static (v0) "LFoo;.observe:(Ljava/lang/Object;)V")
      (return-void)
     )
    )
  )"));
  auto* base = base_creator.create();

  m_cc->set_super(base->get_type());
  add_instance_field("LFoo;.x:I");
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LBase;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LFoo;.observe:(Ljava/lang/Object;)V"
     (
      (load-param-object v0)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (iget v1 "LFoo;.x:I")
      (move-result-pseudo v2)
      (invoke-static (v2) "LLog;.v:(I)V")
      (return-void)
     )
    )
  )");
  m_cc->add_method(observe);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(observe->get_code()));

  run({base, cls}, nullptr);

  EXPECT_CODE_EQ(observe->get_code(), expected.get());
}

namespace {

// class Base { Base() { onCreate(); } void onCreate() {} }
DexClass* create_base_calling_on_create() {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-virtual (v0) "LBase;.onCreate:()V")
      (return-void)
     )
    )
  )"));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LBase;.onCreate:()V"
     (
      (load-param-object v0)
      (return-void)
     )
    )
  )"));
  return base_creator.create();
}

// Adds a method without code, as a library jar declares it, to `cc`.
DexMethod* add_external_method(ClassCreator* cc,
                               const char* descriptor,
                               DexAccessFlags access,
                               bool is_virtual) {
  auto* ref = DexMethod::make_method(descriptor);
  auto* method = dynamic_cast<DexMethod*>(ref);
  method->set_access(access);
  method->set_virtual(is_virtual);
  method->set_external();
  cc->add_method(method);
  return method;
}

// Creates java.lang.String as an external class, as an app build has it.
// Without its definition, the early-read check would count a String parameter
// as one that may hold the object under construction, since a type without a
// definition may be an interface.
void create_string_class() {
  ClassCreator string_cc(type::java_lang_String());
  string_cc.set_super(type::java_lang_Object());
  string_cc.set_access(ACC_PUBLIC | ACC_FINAL);
  string_cc.set_external();
  string_cc.create();
}

// Creates the external class
//   class ExtBase { public ExtBase() {...} public void hook() {...} }
// whose constructor may call hook().
DexClass* create_external_base() {
  auto* ext_type = DexType::make_type("LExtBase;");
  ClassCreator ext_cc(ext_type);
  ext_cc.set_super(type::java_lang_Object());
  ext_cc.set_external();
  add_external_method(&ext_cc, "LExtBase;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  add_external_method(&ext_cc, "LExtBase;.hook:()V", ACC_PUBLIC,
                      /* is_virtual */ true);
  return ext_cc.create();
}

// Creates Reader's
//   public int read(Object value) { return ((Foo) value).count; }
DexMethod* make_reader_read() {
  auto* read = assembler::method_from_string(R"(
    (method (public) "LReader;.read:(Ljava/lang/Object;)I"
      ((load-param-object v0)
       (load-param-object v1)
       (check-cast v1 "LFoo;")
       (move-result-pseudo-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v1)
       (return v1)))
  )");
  return read;
}

// Creates the external interface `ExtCallback { int read(Object value); }`,
// the external class ExtHelper, whose
// `static int runNow(Object value, ExtCallback callback)` may call
// callback.read(value), and
//   class Reader implements ExtCallback {
//     public int read(Object value) { return ((Foo) value).count; }
//   }
// Returns Reader and Reader.read().
std::pair<DexClass*, DexMethod*> create_external_callback_classes() {
  auto* callback_type = DexType::make_type("LExtCallback;");
  ClassCreator callback_cc(callback_type);
  callback_cc.set_super(type::java_lang_Object());
  callback_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  callback_cc.set_external();
  add_external_method(&callback_cc, "LExtCallback;.read:(Ljava/lang/Object;)I",
                      ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
  auto* callback = callback_cc.create();

  auto* helper_type = DexType::make_type("LExtHelper;");
  ClassCreator helper_cc(helper_type);
  helper_cc.set_super(type::java_lang_Object());
  helper_cc.set_external();
  add_external_method(&helper_cc,
                      "LExtHelper;.runNow:(Ljava/lang/Object;LExtCallback;)I",
                      ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);
  helper_cc.create();

  auto* reader_type = DexType::make_type("LReader;");
  ClassCreator reader_cc(reader_type);
  reader_cc.set_super(type::java_lang_Object());
  reader_cc.add_interface(callback->get_type());
  auto* reader_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LReader;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (return-void)))
  )");
  reader_cc.add_method(reader_ctor);
  auto* read = make_reader_read();
  reader_cc.add_method(read);
  return {reader_cc.create(), read};
}

struct ReaderClasses {
  DexClass* task;
  DexClass* reader;
  DexMethod* read;
};

// Creates the external classes
//   abstract class ExtReader { public abstract int read(Object value); }
//   class ExtTask { ExtTask(...) {...} }
// whose constructor, declared by `task_ctor`, may call read(this) on the
// readers it is given, and
//   class Reader extends ExtReader {
//     public int read(Object value) { return ((Foo) value).count; }
//   }
ReaderClasses create_reader_classes(const char* task_ctor) {
  auto* ext_reader_type = DexType::make_type("LExtReader;");
  ClassCreator ext_reader_cc(ext_reader_type);
  ext_reader_cc.set_super(type::java_lang_Object());
  ext_reader_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  ext_reader_cc.set_external();
  add_external_method(&ext_reader_cc, "LExtReader;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  add_external_method(&ext_reader_cc, "LExtReader;.read:(Ljava/lang/Object;)I",
                      ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
  auto* ext_reader = ext_reader_cc.create();

  auto* task_type = DexType::make_type("LExtTask;");
  ClassCreator task_cc(task_type);
  task_cc.set_super(type::java_lang_Object());
  task_cc.set_external();
  add_external_method(&task_cc, task_ctor, ACC_PUBLIC | ACC_CONSTRUCTOR,
                      /* is_virtual */ false);
  auto* task = task_cc.create();

  auto* reader_type = DexType::make_type("LReader;");
  ClassCreator reader_cc(reader_type);
  reader_cc.set_super(ext_reader->get_type());
  auto* reader_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LReader;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtReader;.<init>:()V")
       (return-void)))
  )");
  reader_cc.add_method(reader_ctor);
  auto* read = make_reader_read();
  reader_cc.add_method(read);
  auto* reader = reader_cc.create();
  return {task, reader, read};
}

// Creates the external classes
//   class Throwable {
//     public Throwable() { fillInStackTrace(); }
//     public Throwable fillInStackTrace() {...}
//   }
//   class Exception extends Throwable { public Exception() {...} }
// and returns Exception.
DexClass* create_exception_classes() {
  ClassCreator throwable_cc(type::java_lang_Throwable());
  throwable_cc.set_super(type::java_lang_Object());
  throwable_cc.set_external();
  add_external_method(&throwable_cc, "Ljava/lang/Throwable;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  add_external_method(
      &throwable_cc,
      "Ljava/lang/Throwable;.fillInStackTrace:()Ljava/lang/Throwable;",
      ACC_PUBLIC, /* is_virtual */ true);
  throwable_cc.create();

  auto* exception_type = DexType::make_type("Ljava/lang/Exception;");
  ClassCreator exception_cc(exception_type);
  exception_cc.set_super(type::java_lang_Throwable());
  exception_cc.set_external();
  add_external_method(&exception_cc, "Ljava/lang/Exception;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  return exception_cc.create();
}

} // namespace

TEST_F(FinalInlineTest, overrideCalledBySuperclassConstructorBlocksInference) {
  // Java:
  //   class Base { Base() { onCreate(); } void onCreate() {} }
  //   class Foo extends Base {
  //     int x;
  //     Foo() { super(); x = 1; }
  //     @Override void onCreate() { Log.v(x); }
  //   }
  // Base() runs Foo.onCreate() before x is written, which logs 0. The call
  // was only followed to Base.onCreate(), so the read was folded to 1.
  auto* base = create_base_calling_on_create();
  m_cc->set_super(base->get_type());
  add_instance_field("LFoo;.x:I");
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LBase;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* on_create = assembler::method_from_string(R"(
    (method (public) "LFoo;.onCreate:()V"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v1)
      (invoke-static (v1) "LLog;.v:(I)V")
      (return-void)
     )
    )
  )");
  m_cc->add_method(on_create);
  auto* cls = m_cc->create();
  auto expected = assembler::ircode_from_string(
      assembler::to_string(on_create->get_code()));

  run({base, cls}, nullptr);

  EXPECT_CODE_EQ(on_create->get_code(), expected.get());
}

TEST_F(FinalInlineTest, overrideInSubclassBlocksInference) {
  // Java:
  //   class Foo { int x; Foo() { init(); x = 1; } void init() {} }
  //   class Sub extends Foo { @Override void init() { Log.v(x); } }
  // `new Sub()` runs Sub.init() before x is written, which logs 0. The call
  // was only followed to Foo.init(), so the read was folded to 1.
  add_instance_field("LFoo;.x:I");
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-virtual (v0) "LFoo;.init:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public) "LFoo;.init:()V"
     (
      (load-param-object v0)
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(cls->get_type());
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LSub;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LFoo;.<init>:()V")
      (return-void)
     )
    )
  )"));
  auto* init = assembler::method_from_string(R"(
    (method (public) "LSub;.init:()V"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v1)
      (invoke-static (v1) "LLog;.v:(I)V")
      (return-void)
     )
    )
  )");
  sub_creator.add_method(init);
  auto* sub = sub_creator.create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(init->get_code()));

  run({cls, sub}, nullptr);

  EXPECT_CODE_EQ(init->get_code(), expected.get());
}

TEST_F(FinalInlineTest, overrideInUnrelatedClassAllowsInference) {
  // Java:
  //   class Base { Base() { onCreate(); } void onCreate() {} }
  //   class Foo extends Base { int x; Foo() { super(); x = 1; } }
  //   class Other extends Base {
  //     static Foo last;
  //     @Override void onCreate() { Log.v(last.x); }
  //   }
  // Other.onCreate() cannot run for a Foo, so reads of x are still folded.
  auto* base = create_base_calling_on_create();
  m_cc->set_super(base->get_type());
  add_instance_field("LFoo;.x:I");
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LBase;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();

  ClassCreator other_creator(DexType::make_type("LOther;"));
  other_creator.set_super(base->get_type());
  other_creator.add_field(DexField::make_field("LOther;.last:LFoo;")
                              ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  other_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LOther;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LBase;.<init>:()V")
      (return-void)
     )
    )
  )"));
  other_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LOther;.onCreate:()V"
     (
      (load-param-object v0)
      (sget-object "LOther;.last:LFoo;")
      (move-result-pseudo-object v1)
      (iget v1 "LFoo;.x:I")
      (move-result-pseudo v2)
      (invoke-static (v2) "LLog;.v:(I)V")
      (return-void)
     )
    )
  )"));
  auto* other = other_creator.create();

  run({base, cls, other}, nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 1)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, undefinedInterfaceMakesInheritedImplementationUnknown) {
  // Java, where Missing has no definition in the input:
  //   interface I { void m(); }
  //   abstract class Foo implements I, Missing {
  //     int x;
  //     Foo() { super(); m(); x = 1; }
  //   }
  // Foo declares no m(), so the m() it inherits may be a default method of
  // Missing, which cannot be inspected: x is treated as read and not inferred.
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());
  i_creator.add_method(
      DexMethod::make_method("LI;.m:()V")
          ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true));
  auto* i_cls = i_creator.create();

  m_cc->set_access(ACC_PUBLIC | ACC_ABSTRACT);
  m_cc->add_interface(i_cls->get_type());
  m_cc->add_interface(DexType::make_type("LMissing;"));
  add_instance_field("LFoo;.x:I");
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-interface (v0) "LI;.m:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(reader->get_code()));

  run({i_cls, cls}, nullptr);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, defaultMethodOfSubclassInterfaceBlocksInference) {
  // Java:
  //   interface I { default void m() {} }
  //   interface J extends I {
  //     @Override default void m() { Log.v(((Foo) this).x); }
  //   }
  //   class Foo implements I {
  //     int x;
  //     Foo() { I self = this; self.m(); x = 1; }
  //   }
  //   class Sub extends Foo implements J {}
  // `new Sub()` runs J.m() before x is written, which logs 0. Only Sub
  // implements J, so a check of the defaults Foo inherits misses J.m().
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());
  i_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LI;.m:()V"
     (
      (load-param-object v0)
      (return-void)
     )
    )
  )"));
  auto* i_cls = i_creator.create();

  ClassCreator j_creator(DexType::make_type("LJ;"));
  j_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  j_creator.set_super(type::java_lang_Object());
  j_creator.add_interface(i_cls->get_type());
  auto* j_m = assembler::method_from_string(R"(
    (method (public) "LJ;.m:()V"
     (
      (load-param-object v0)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v1)
      (invoke-static (v1) "LLog;.v:(I)V")
      (return-void)
     )
    )
  )");
  j_creator.add_method(j_m);
  auto* j_cls = j_creator.create();

  m_cc->add_interface(i_cls->get_type());
  add_instance_field("LFoo;.x:I");
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-interface (v0) "LI;.m:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(cls->get_type());
  sub_creator.add_interface(j_cls->get_type());
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LSub;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LFoo;.<init>:()V")
      (return-void)
     )
    )
  )"));
  auto* sub = sub_creator.create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(j_m->get_code()));

  run({i_cls, j_cls, cls, sub}, nullptr);

  EXPECT_CODE_EQ(j_m->get_code(), expected.get());
}

TEST_F(FinalInlineTest, readOfOwnFieldOfOtherObjectBlocksInference) {
  m_cc->add_field(DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC));
  m_cc->add_field(DexField::make_field("LFoo;.y:I")->make_concrete(ACC_PUBLIC));
  // Java: Foo(Holder h) { y = h.foo.x; x = 1; }
  // The read is of another Foo's x, which is 1 for any fully constructed Foo,
  // not of this.x, which is still 0.
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LHolder;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (iget-object v1 "LHolder;.foo:LFoo;")
      (move-result-pseudo-object v2)
      (iget v2 "LFoo;.x:I")
      (move-result-pseudo v4)
      (iput v4 v0 "LFoo;.y:I")
      (const v3 1)
      (iput v3 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getY:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.y:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(reader->get_code()));

  run({cls}, nullptr);

  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, writeToOwnFieldOfOtherObjectIsKept) {
  m_cc->add_field(DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC));
  // Java: Foo(Holder h) { x = 1; h.foo.x = 1; }
  // The second store goes to another Foo, so it is not a repeated store to
  // this.x.
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LHolder;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v3 1)
      (iput v3 v0 "LFoo;.x:I")
      (iget-object v1 "LHolder;.foo:LFoo;")
      (move-result-pseudo-object v2)
      (iput v3 v2 "LFoo;.x:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(ctor->get_code()));

  run({cls}, nullptr);

  EXPECT_CODE_EQ(ctor->get_code(), expected.get());
}

TEST_F(FinalInlineTest, fieldOfOtherClassOnOtherObjectAllowsInference) {
  // Java:
  //   class Holder { int count; }
  //   class Foo { int x; Foo(Holder h) { h.count = 2; x = 1; } }
  // Only the class's own fields on other objects block inference.
  ClassCreator holder_creator(DexType::make_type("LHolder;"));
  holder_creator.set_super(type::java_lang_Object());
  holder_creator.add_field(
      DexField::make_field("LHolder;.count:I")->make_concrete(ACC_PUBLIC));
  auto* holder = holder_creator.create();

  m_cc->add_field(DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LHolder;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v2 2)
      (iput v2 v1 "LHolder;.count:I")
      (const v3 1)
      (iput v3 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();

  run({holder, cls}, nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 1)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, innerConstructorWritingOuterObjectBlocksInference) {
  // Java:
  //   class Foo {
  //     static Holder HOLDER;  // HOLDER.foo is the Foo under construction
  //     int x;
  //     Foo(Holder h) {
  //       x = 1;
  //       if (h != null) new Foo(null); else HOLDER.foo.x = 2;
  //     }
  //   }
  // `new Foo(HOLDER)` ends with x == 2, so getX() must not be folded.
  m_cc->add_field(DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC));
  m_cc->add_field(DexField::make_field("LFoo;.HOLDER:LHolder;")
                      ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LHolder;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v2 1)
      (iput v2 v0 "LFoo;.x:I")
      (if-eqz v1 :else)
      (new-instance "LFoo;")
      (move-result-pseudo-object v3)
      (const v4 0)
      (invoke-direct (v3 v4) "LFoo;.<init>:(LHolder;)V")
      (:join)
      (return-void)
      (:else)
      (sget-object "LFoo;.HOLDER:LHolder;")
      (move-result-pseudo-object v5)
      (iget-object v5 "LHolder;.foo:LFoo;")
      (move-result-pseudo-object v6)
      (const v7 2)
      (iput v7 v6 "LFoo;.x:I")
      (goto :join)
     )
    )
  )"));
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getX:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();
  auto expected_reader =
      assembler::ircode_from_string(assembler::to_string(reader->get_code()));

  run({cls}, nullptr);

  EXPECT_CODE_EQ(reader->get_code(), expected_reader.get());
}

TEST_F(FinalInlineTest, callReceivingThisKeepsStoreOfFieldWrittenElsewhere) {
  // Java:
  //   class Foo { int x; Foo() { x = 1; Util.reset(this); x = 1; } }
  //   class Util { static void reset(Foo f) { f.x = 0; } }
  // reset() changes x, so the second store is not redundant.
  ClassCreator util_creator(DexType::make_type("LUtil;"));
  util_creator.set_super(type::java_lang_Object());
  util_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LUtil;.reset:(LFoo;)V"
     (
      (load-param-object v0)
      (const v1 0)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* util = util_creator.create();

  m_cc->add_field(DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC));
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (invoke-static (v0) "LUtil;.reset:(LFoo;)V")
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(ctor->get_code()));

  run({cls, util}, nullptr);

  EXPECT_CODE_EQ(ctor->get_code(), expected.get());
}

TEST_F(FinalInlineTest,
       callReachingSavedThisKeepsStoreOfFieldWrittenElsewhere) {
  // Java:
  //   class Base { Base() { Registry.last = this; } }
  //   class Foo extends Base {
  //     int x;
  //     Foo() { super(); x = 1; Registry.reset(); x = 1; }
  //   }
  //   class Registry {
  //     static Base last;
  //     static void reset() { ((Foo) last).x = 0; }
  //   }
  // reset() takes no arguments but reaches this through Registry.last, so the
  // second store is not redundant.
  ClassCreator registry_creator(DexType::make_type("LRegistry;"));
  registry_creator.set_super(type::java_lang_Object());
  registry_creator.add_field(DexField::make_field("LRegistry;.last:LBase;")
                                 ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  registry_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LRegistry;.reset:()V"
     (
      (sget-object "LRegistry;.last:LBase;")
      (move-result-pseudo-object v0)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (const v2 0)
      (iput v2 v1 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* registry = registry_creator.create();

  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (sput-object v0 "LRegistry;.last:LBase;")
      (return-void)
     )
    )
  )"));
  auto* base = base_creator.create();

  m_cc->set_super(base->get_type());
  m_cc->add_field(DexField::make_field("LFoo;.x:I")->make_concrete(ACC_PUBLIC));
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LBase;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (invoke-static () "LRegistry;.reset:()V")
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )");
  m_cc->add_method(ctor);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(ctor->get_code()));

  run({registry, base, cls}, nullptr);

  EXPECT_CODE_EQ(ctor->get_code(), expected.get());
}

TEST_F(FinalInlineTest, clinitWithNothingToEncodeIsStillSimplified) {
  // Nothing in this <clinit> can be encoded, so its analysis runs once; the
  // dead `const` is removed all the same.
  create_field_with_zero_value("LFoo;.DEFAULT:LFoo;", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  auto* clinit = assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (const v1 5)
      (new-instance "LFoo;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LFoo;.<init>:()V")
      (sput-object v0 "LFoo;.DEFAULT:LFoo;")
      (return-void)
     )
    )
  )");
  m_cc->add_method(clinit);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();
  auto expected = assembler::ircode_from_string(R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LFoo;.<init>:()V")
      (sput-object v0 "LFoo;.DEFAULT:LFoo;")
      (return-void)
    )
  )");

  run({cls}, /* xstores */ nullptr);

  ASSERT_EQ(cls->get_clinit(), clinit);
  EXPECT_CODE_EQ(clinit->get_code(), expected.get());
}

// Java:
//   interface Callback {  // kept
//     default void run() {}
//   }
//   class Foo {
//     static int x;
//     static { Holder.callback.run(); x = 5; }
//   }
// A `Proxy` may implement the kept `Callback` with a handler that reads `x`
// before it is 5, so `x` keeps its encoded value 0.
TEST_F(FinalInlineTest,
       fieldReadByRuntimeImplementationOfKeptInterfaceNotEncoded) {
  ClassCreator callback_creator(DexType::make_type("LCallback;"));
  callback_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  callback_creator.set_super(type::java_lang_Object());
  callback_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LCallback;.run:()V"
      ((return-void)))
  )"));
  auto* callback = callback_creator.create();
  DexMethod::get_method("LCallback;.run:()V")->as_def()->rstate.set_root();

  ClassCreator holder_creator(DexType::make_type("LHolder;"));
  holder_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LHolder;.callback:LCallback;", &holder_creator);
  auto* holder = holder_creator.create();

  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (sget-object "LHolder;.callback:LCallback;")
        (move-result-pseudo-object v0)
        (invoke-interface (v0) "LCallback;.run:()V")
        (const v0 5)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  auto* foo = m_cc->create();

  run({callback, holder, foo}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// Java, where `C`'s initializer calls `N.n` only on a branch that its own
// constant propagation proves dead:
//   class E { static int e; static { M.m(); } }
//   class M { static void m() { int t = C.c; } }
//   class C extends E {
//     static int c;
//     static {
//       touch();
//       int z = 0;
//       if (z != 0) { ((N) null).n(); }
//       c = 1;
//     }
//     static void touch() {}
//   }
//   class D extends E {
//     static final int X;
//     static { int t = C.c; X = 5; }
//   }
//   class N extends D { void n() { int t = D.X; } }
// Analyzing `E`'s initializer summarizes `C`'s, whose call of `N.n` reads
// `X`. Simplifying `C`'s initializer then removes that call, but `D`'s
// initializer starts `C`'s through that summary, so `X` stays unencoded,
// where a summary of the simplified initializer would let it be 5.
// Summaries are cached before the pass simplifies the initializers they
// describe. That is sound: a stale summary holds only extra reads, which
// can only keep a field unencoded.
TEST_F(FinalInlineTest, summaryOfSimplifiedInitializerKeepsFieldUnencoded) {
  ClassCreator e_creator(DexType::make_type("LE;"));
  e_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LE;.e:I", &e_creator);
  e_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LE;.<clinit>:()V"
      (
        (invoke-static () "LM;.m:()V")
        (return-void)
      )
    )
  )"));
  auto* e_cls = e_creator.create();

  ClassCreator m_creator(DexType::make_type("LM;"));
  m_creator.set_super(type::java_lang_Object());
  m_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LM;.m:()V"
      (
        (sget "LC;.c:I")
        (move-result-pseudo v0)
        (return-void)
      )
    )
  )"));
  auto* m_cls = m_creator.create();

  ClassCreator c_creator(DexType::make_type("LC;"));
  c_creator.set_super(DexType::make_type("LE;"));
  create_field_with_zero_value("LC;.c:I", &c_creator);
  c_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LC;.<clinit>:()V"
      (
        (invoke-static () "LC;.touch:()V")
        (const v0 0)
        (if-nez v0 :dead)
        (const v1 1)
        (sput v1 "LC;.c:I")
        (return-void)
        (:dead)
        (const v2 0)
        (invoke-virtual (v2) "LN;.n:()V")
        (return-void)
      )
    )
  )"));
  c_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LC;.touch:()V"
      (
        (return-void)
      )
    )
  )"));
  auto* c_cls = c_creator.create();

  ClassCreator d_creator(DexType::make_type("LD;"));
  d_creator.set_super(DexType::make_type("LE;"));
  auto* field_x = create_field_with_zero_value(
      "LD;.X:I", &d_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  d_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LD;.<clinit>:()V"
      (
        (sget "LC;.c:I")
        (move-result-pseudo v0)
        (const v1 5)
        (sput v1 "LD;.X:I")
        (return-void)
      )
    )
  )"));
  auto* d_cls = d_creator.create();

  ClassCreator n_creator(DexType::make_type("LN;"));
  n_creator.set_super(DexType::make_type("LD;"));
  n_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LN;.n:()V"
      (
        (load-param-object v1)
        (sget "LD;.X:I")
        (move-result-pseudo v0)
        (return-void)
      )
    )
  )"));
  auto* n_cls = n_creator.create();

  run({e_cls, m_cls, c_cls, d_cls, n_cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// Java:
//   class Base {
//     static { install(); }
//     static void install() { Sub.a = 7; }
//   }
//   class Sub extends Base {
//     static int a;
//     static int copy = a + 1;
//   }
// Initializing `Sub` first runs `Base`'s initializer, which writes 7 to `a`,
// and ART stores no encoded value for `a`, so `copy` is 8, not 1.
TEST_F(FinalInlineTest, fieldWrittenBySuperclassInitializerNotAssumedDefault) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LBase;.install:()V")
        (return-void)
      )
    )
  )"));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBase;.install:()V"
      (
        (const v0 7)
        (sput v0 "LSub;.a:I")
        (return-void)
      )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(DexType::make_type("LBase;"));
  create_field_with_zero_value("LSub;.a:I", &sub_creator);
  auto* field_copy = create_field_with_zero_value("LSub;.copy:I", &sub_creator);
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LSub;.<clinit>:()V"
      (
        (sget "LSub;.a:I")
        (move-result-pseudo v0)
        (add-int/lit v0 v0 1)
        (sput v0 "LSub;.copy:I")
        (return-void)
      )
    )
  )"));
  auto* sub = sub_creator.create();

  run({base, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_copy->get_static_value()->value(), 0);
  ASSERT_NE(sub->get_clinit(), nullptr);
}

// Java:
//   class Base {
//     static { install(); }
//     static void install() { Sub.a = 7; }
//   }
//   class Sub extends Base {
//     static int a;
//     static final int c = 5;
//     static int copy = a + 1;
//   }
// Initializing `Sub` first runs `Base`'s initializer, which writes 7 to `a`.
// ART then stores 0 into `a` only while `a` sorts before `c`, the last field
// with a nonzero encoded value; renaming `c` to sort first leaves 7 in `a`.
// So `copy` is 1 or 8 depending on the final field order.
TEST_F(FinalInlineTest, fieldWrittenBySuperclassInitializerNotAssumedStored) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LBase;.install:()V")
        (return-void)
      )
    )
  )"));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBase;.install:()V"
      (
        (const v0 7)
        (sput v0 "LSub;.a:I")
        (return-void)
      )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(DexType::make_type("LBase;"));
  create_field_with_zero_value("LSub;.a:I", &sub_creator);
  auto* field_c = create_field_with_zero_value(
      "LSub;.c:I", &sub_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  field_c->get_static_value()->value(5);
  auto* field_copy = create_field_with_zero_value("LSub;.copy:I", &sub_creator);
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LSub;.<clinit>:()V"
      (
        (sget "LSub;.a:I")
        (move-result-pseudo v0)
        (add-int/lit v0 v0 1)
        (sput v0 "LSub;.copy:I")
        (return-void)
      )
    )
  )"));
  auto* sub = sub_creator.create();

  run({base, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_copy->get_static_value()->value(), 0);
  ASSERT_NE(sub->get_clinit(), nullptr);
}

// Java:
//   class Base {
//     static { install(); }
//     static void install() { Sub.a = 7; }
//   }
//   class Sub extends Base {
//     static int a;
//     static final int z;
//     static { z = 5; }  // as after inlining
//   }
// `Base`'s initializer may write `a`, so no encoded value of `Sub` changes
// from zero to nonzero: `z` stays unencoded. When `Sub` initializes first,
// encoding it would make ART store 0 into `a` (which sorts before `z`) after
// `Base`'s initializer wrote 7.
TEST_F(FinalInlineTest, fieldAfterOneWrittenBySuperclassInitializerNotEncoded) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LBase;.install:()V")
        (return-void)
      )
    )
  )"));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBase;.install:()V"
      (
        (const v0 7)
        (sput v0 "LSub;.a:I")
        (return-void)
      )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(DexType::make_type("LBase;"));
  auto* field_a = create_field_with_zero_value("LSub;.a:I", &sub_creator);
  auto* field_z = create_field_with_zero_value(
      "LSub;.z:I", &sub_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LSub;.<clinit>:()V"
      (
        (const v0 5)
        (sput v0 "LSub;.z:I")
        (return-void)
      )
    )
  )"));
  auto* sub = sub_creator.create();

  run({base, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_z->get_static_value()->value(), 0);
  EXPECT_EQ(field_a->get_static_value()->value(), 0);
  EXPECT_EQ(sub->get_clinit() != nullptr, true);
}

// Java-like:
//   class Base {
//     static { install(); }
//     static void install() { Sub.a = 7; }
//   }
//   class Sub extends Base {
//     static int a;        // encoded 0
//     static int z = 5;    // encoded 5
//     static { z = 0; }
//   }
// `Base`'s initializer may write `a`, so no encoded value of `Sub` changes
// from nonzero to zero: `z` keeps its encoded 5. When `Sub` initializes
// first, ART stores both encoded values, so `a` is 0 again after `Base`'s
// initializer wrote 7; encoding `z` as 0 would make ART store nothing and
// leave `a` at 7.
TEST_F(FinalInlineTest, encodedValueKeptWhenZeroWouldSkipFieldWrittenBefore) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LBase;.install:()V")
        (return-void)
      )
    )
  )"));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBase;.install:()V"
      (
        (const v0 7)
        (sput v0 "LSub;.a:I")
        (return-void)
      )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(DexType::make_type("LBase;"));
  create_field_with_zero_value("LSub;.a:I", &sub_creator);
  auto* field_z = create_field_with_zero_value("LSub;.z:I", &sub_creator);
  field_z->get_static_value()->value(5);
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LSub;.<clinit>:()V"
      (
        (const v0 0)
        (sput v0 "LSub;.z:I")
        (return-void)
      )
    )
  )"));
  auto* sub = sub_creator.create();

  run({base, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_z->get_static_value()->value(), 5);
}

// Java:
//   class Base {
//     static { install(); }
//     static void install() { Sub.A0 = 7; }
//   }
//   class Sub extends Base {
//     static int A;
//     static int A0;
//     static { A = 5; }  // as after inlining
//   }
// `Base`'s initializer may write `A0`, so `A` stays unencoded although it sorts
// before `A0`: encoding `A = 5` would make ART store nothing into `A0` in this
// order; once renaming moves `A` after `A0`, ART would store 0 into it after
// `Base`'s initializer wrote 7 when `Sub` initializes first.
TEST_F(FinalInlineTest,
       fieldBeforeOneWrittenBySuperclassInitializerNotEncoded) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LBase;.install:()V")
        (return-void)
      )
    )
  )"));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBase;.install:()V"
      (
        (const v0 7)
        (sput v0 "LSub;.A0:I")
        (return-void)
      )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(DexType::make_type("LBase;"));
  auto* field_a = create_field_with_zero_value("LSub;.A:I", &sub_creator);
  auto* field_a0 = create_field_with_zero_value("LSub;.A0:I", &sub_creator);
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LSub;.<clinit>:()V"
      (
        (const v0 5)
        (sput v0 "LSub;.A:I")
        (return-void)
      )
    )
  )"));
  auto* sub = sub_creator.create();
  ASSERT_EQ(sub->get_sfields().front(), field_a);

  run({base, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_a->get_static_value()->value(), 0);
  EXPECT_EQ(field_a0->get_static_value()->value(), 0);
  EXPECT_NE(sub->get_clinit(), nullptr);
}

TEST_F(FinalInlineTest, initClassIsADep) {
  // Java:
  //   class A { static { Sink.record(B.y); } static int five() { return 5; } }
  //   class B { static int y = A.five(); }
  // When B is initialized first, it starts A's initializer, which records 0.
  // Inlining A.five() leaves `init-class A` in B's initializer, so A and B
  // still form an initialization cycle and B.y must not be encoded as 5.
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  auto* a_clinit = assembler::method_from_string(R"(
    (method (public static constructor) "LA;.<clinit>:()V"
     (
      (sget "LB;.y:I")
      (move-result-pseudo v0)
      (invoke-static (v0) "LSink;.record:(I)V")
      (return-void)
     )
    )
  )");
  a_creator.add_method(a_clinit);
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LA;.five:()I"
     (
      (const v0 5)
      (return v0)
     )
    )
  )"));
  auto* a_cls = a_creator.create();

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());
  auto* field_y = create_field_with_zero_value("LB;.y:I", &b_creator);
  auto* b_clinit = assembler::method_from_string(R"(
    (method (public static constructor) "LB;.<clinit>:()V"
     (
      (init-class "LA;")
      (const v0 5)
      (sput v0 "LB;.y:I")
      (return-void)
     )
    )
  )");
  b_creator.add_method(b_clinit);
  auto* b_cls = b_creator.create();
  auto expected_b =
      assembler::ircode_from_string(assembler::to_string(b_clinit->get_code()));
  auto expected_a =
      assembler::ircode_from_string(assembler::to_string(a_clinit->get_code()));

  run({b_cls, a_cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 0);
  ASSERT_EQ(b_cls->get_clinit(), b_clinit);
  EXPECT_CODE_EQ(b_clinit->get_code(), expected_b.get());
  ASSERT_EQ(a_cls->get_clinit(), a_clinit);
  EXPECT_CODE_EQ(a_clinit->get_code(), expected_a.get());
}

TEST_F(FinalInlineTest, callOnSuperclassWithoutDefinitionBlocksInference) {
  // Java, where LibBase has no definition:
  //   class D extends LibBase { D() { onInit(); } }
  //   class Foo extends D {
  //     int x;
  //     Foo() { super(); x = 1; }
  //     void onInit() { Log.v(x); }
  //   }
  // LibBase.onInit() may dispatch to Foo.onInit(), which logs 0 while x is
  // still unwritten. D() also passes the object to LibBase's constructor,
  // which has no definition and may call onInit() itself, so no field of Foo
  // is eligible.
  ClassCreator d_creator(DexType::make_type("LD;"));
  d_creator.set_super(DexType::make_type("LLibBase;"));
  d_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LD;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LLibBase;.<init>:()V")
      (invoke-virtual (v0) "LLibBase;.onInit:()V")
      (return-void)
     )
    )
  )"));
  auto* d = d_creator.create();

  m_cc->set_super(d->get_type());
  add_instance_field("LFoo;.x:I");
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LD;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* on_init = assembler::method_from_string(R"(
    (method (public) "LFoo;.onInit:()V"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.x:I")
      (move-result-pseudo v1)
      (invoke-static (v1) "LLog;.v:(I)V")
      (return-void)
     )
    )
  )");
  m_cc->add_method(on_init);
  auto* cls = m_cc->create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(on_init->get_code()));

  run({d, cls}, nullptr);

  EXPECT_CODE_EQ(on_init->get_code(), expected.get());
}

// `LBase;.<clinit>` calls `LHelper;.h` before it assigns 5 to `x`. `h` reads
// `x` through the subclass, as `LSub;.x`, and sees 0. So `x` must keep its
// encoded value 0.
TEST_F(FinalInlineTest, fieldReadThroughSubclassNotEncoded) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  auto* field_x = create_field_with_zero_value("LBase;.x:I", &base_creator);
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LHelper;.h:()I")
        (const v0 5)
        (sput v0 "LBase;.x:I")
        (return-void)
      )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(DexType::make_type("LBase;"));
  auto* sub = sub_creator.create();

  ClassCreator helper_creator(DexType::make_type("LHelper;"));
  helper_creator.set_super(type::java_lang_Object());
  helper_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LHelper;.h:()I"
      (
        (sget "LSub;.x:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )"));
  auto* helper = helper_creator.create();

  run({base, sub, helper}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}
// `LFoo;.<clinit>` calls `touchBar` before it assigns 5 to `x`. Its read of
// `LBar;.y` initializes `LBar;`, whose initializer copies `x`, still 0, into
// `z`. So `x` must keep its encoded value 0.
TEST_F(FinalInlineTest, fieldReadByTriggeredClassInitializerNotEncoded) {
  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (invoke-static () "LFoo;.touchBar:()V")
        (const v0 5)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.touchBar:()V"
      (
        (sget "LBar;.y:I")
        (move-result-pseudo v0)
        (return-void)
      )
    )
  )"));
  auto* foo = m_cc->create();

  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.y:I", &bar_creator);
  create_field_with_zero_value("LBar;.z:I", &bar_creator);
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBar;.<clinit>:()V"
      (
        (sget "LFoo;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LBar;.z:I")
        (return-void)
      )
    )
  )"));
  auto* bar = bar_creator.create();

  run({foo, bar}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// `LFoo;.<clinit>` calls `helper`, whose call of `LBar;.touch` initializes
// `LBar;`, and `LBar;.<clinit>` copies `x`, still 0, into `z`. That `touch`
// is an allowed opaque callee, assumed not to read fields itself, does not
// stop it from initializing `LBar;`, so `x` must keep its encoded value 0.
TEST_F(FinalInlineTest, fieldReadByClassInitializerOfOpaqueCalleeNotEncoded) {
  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (invoke-static () "LFoo;.helper:()V")
        (const v0 5)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.helper:()V"
      (
        (invoke-static () "LBar;.touch:()V")
        (return-void)
      )
    )
  )"));
  auto* foo = m_cc->create();

  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.z:I", &bar_creator);
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBar;.<clinit>:()V"
      (
        (sget "LFoo;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LBar;.z:I")
        (return-void)
      )
    )
  )"));
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.touch:()V"
      (
        (return-void)
      )
    )
  )"));
  auto* bar = bar_creator.create();
  Scope scope{foo, bar};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  constant_propagation::NullCheckMethods null_check_methods;
  size_t deleted_clinits = 0;

  final_inline::analyze_and_simplify_clinits(
      scope, init_classes_with_side_effects, /* xstores */ nullptr,
      /* blocklist_types */ {}, {"LBar;.touch:()V"}, null_check_methods,
      *method_override_graph::build_graph(scope),
      method::gather_method_handle_pins(scope),
      init_deps::reverse_tsort_by_clinit_deps(scope), &deleted_clinits);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// `LBase;.<clinit>` calls `LHelper;.run`, which creates an `LSub;` and calls
// `m` on it, before it assigns 5 to `x`. When initializing `LSub;` starts
// `LBase;.<clinit>`, its superinterface `LI;`, which declares a default
// method, is initialized only after `LBase;`, so the read of `LI;.y` in `m`
// runs `LI;.<clinit>`, which copies `x`, still 0, into `z`. So `x` must keep
// its encoded value 0.
TEST_F(FinalInlineTest, fieldReadByUninitializedSuperinterfaceNotEncoded) {
  ClassCreator helper_creator(DexType::make_type("LHelper;"));
  helper_creator.set_super(type::java_lang_Object());
  helper_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LHelper;.run:()V"
      (
        (new-instance "LSub;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "LSub;.<init>:()V")
        (invoke-virtual (v0) "LSub;.m:()V")
        (return-void)
      )
    )
  )"));
  auto* helper = helper_creator.create();

  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  auto* field_x = create_field_with_zero_value("LBase;.x:I", &base_creator);
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LHelper;.run:()V")
        (const v0 5)
        (sput v0 "LBase;.x:I")
        (return-void)
      )
    )
  )"));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (return-void)
      )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LI;.y:I", &i_creator);
  create_field_with_zero_value("LI;.z:I", &i_creator);
  i_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LI;.<clinit>:()V"
      (
        (sget "LBase;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LI;.z:I")
        (return-void)
      )
    )
  )"));
  i_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LI;.defaultMethod:()V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )"));
  auto* i_cls = i_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(DexType::make_type("LBase;"));
  sub_creator.add_interface(DexType::make_type("LI;"));
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LSub;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "LBase;.<init>:()V")
        (return-void)
      )
    )
  )"));
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LSub;.m:()V"
      (
        (load-param-object v1)
        (sget "LI;.y:I")
        (move-result-pseudo v0)
        (return-void)
      )
    )
  )"));
  auto* sub = sub_creator.create();

  run({helper, base, i_cls, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// `LFoo;.<clinit>` calls `helper`, which calls `LBar;.get`, before it assigns
// 5 to `x`. `get` is assumed to have no side effects, but such a call may stay,
// so it initializes `LBar;` like any other static call, and `LBar;.<clinit>`
// reads `x`, still 0. So `x` must keep its encoded value 0.
TEST_F(FinalInlineTest,
       fieldReadByInitializerOfAssumeNoSideEffectsCalleeNotEncoded) {
  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  create_field_with_zero_value("LFoo;.y:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (invoke-static () "LFoo;.helper:()I")
        (move-result v0)
        (sput v0 "LFoo;.y:I")
        (const v0 5)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.helper:()I"
      (
        (invoke-static () "LBar;.get:()I")
        (move-result v0)
        (return v0)
      )
    )
  )"));
  auto* foo = m_cc->create();

  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.z:I", &bar_creator);
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBar;.<clinit>:()V"
      (
        (sget "LFoo;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LBar;.z:I")
        (return-void)
      )
    )
  )"));
  auto* get = assembler::method_from_string(R"(
    (method (public static) "LBar;.get:()I"
      (
        (const v0 1)
        (return v0)
      )
    )
  )");
  get->rstate.set_assumenosideeffects();
  bar_creator.add_method(get);
  auto* bar = bar_creator.create();

  run({foo, bar}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// `LFoo;.<clinit>` reads `LBar;.y`, which starts `LBar;.<clinit>`, and only
// `LFoo;` is in the scope that the pass simplifies. `LBar;.<clinit>` calls
// `helper`, which reads no field of `LFoo;`, so `x` can be encoded.
TEST_F(FinalInlineTest, fieldNotReadByInitializerOutsideTheScopeEncoded) {
  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (sget "LBar;.y:I")
        (move-result-pseudo v0)
        (const v0 5)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  auto* foo = m_cc->create();

  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.y:I", &bar_creator);
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBar;.<clinit>:()V"
      (
        (invoke-static () "LBar;.helper:()V")
        (return-void)
      )
    )
  )"));
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.helper:()V"
      (
        (return-void)
      )
    )
  )"));
  auto* bar = bar_creator.create();
  walk::code(Scope{foo, bar},
             [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  Scope scope{foo};
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  constant_propagation::NullCheckMethods null_check_methods;
  size_t deleted_clinits = 0;

  final_inline::analyze_and_simplify_clinits(
      scope, init_classes_with_side_effects, /* xstores */ nullptr,
      /* blocklist_types */ {}, /* allowed_opaque_callee_names */ {},
      null_check_methods, *method_override_graph::build_graph(scope),
      method::gather_method_handle_pins(scope),
      init_deps::reverse_tsort_by_clinit_deps(scope), &deleted_clinits);

  EXPECT_EQ(field_x->get_static_value()->value(), 5);
}

// Synthetic example:
//   class A { static int x = B.x; }
//   class B { static int x = A.x; }
// Both classes have a dependency, so no class without one leads to the cycle,
// which must still be counted.
TEST_F(FinalInlineTest, clinitCycleWithoutRootIsCounted) {
  auto make_class = [](const std::string& name, const std::string& read) {
    return assembler::class_from_string(
        "(class (public) \"" + name + ";\" (field (public static) \"" + name +
        ";.x:I\") (method (static constructor) "
        "\"" +
        name + ";.<clinit>:()V\" ((sget \"" + read +
        ";.x:I\") (move-result-pseudo v0) "
        "(sput v0 \"" +
        name + ";.x:I\") (return-void))))");
  };
  Scope scope{make_class("LA", "LB"), make_class("LB", "LA")};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  ConfigFiles conf(Json::nullValue);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  constant_propagation::NullCheckMethods null_check_methods;
  auto method_override_graph = method_override_graph::build_graph(scope);

  auto stats = FinalInlinePassV2::run(
      scope, conf, /* min_sdk */ 0, init_classes_with_side_effects,
      /* xstores */ nullptr, null_check_methods, *method_override_graph,
      method::gather_method_handle_pins(scope));

  EXPECT_EQ(stats.possible_cycles, 1);
  EXPECT_EQ(stats.left_out_classes, 2);
}

TEST_F(FinalInlineTest, staticFieldOfInterfaceReadThroughImplementorIsADep) {
  // Java:
  //   interface I { int X = A.Y + 1; }
  //   class Impl implements I {}
  //   class A { static int t = Impl.X; static final int Y = A.five(); }
  // Reading Impl.X initializes I, the interface that declares X, so A and I
  // form an initialization cycle. When A is initialized first, I's <clinit>
  // reads A.Y while it is still 0 and sets X to 1, not 6.
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* field_x = create_field_with_zero_value(
      "LI;.X:I", &i_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  auto* i_clinit = assembler::method_from_string(R"(
    (method (public static constructor) "LI;.<clinit>:()V"
     (
      (sget "LA;.Y:I")
      (move-result-pseudo v0)
      (add-int/lit v0 v0 1)
      (sput v0 "LI;.X:I")
      (return-void)
     )
    )
  )");
  i_creator.add_method(i_clinit);
  auto* i_cls = i_creator.create();

  ClassCreator impl_creator(DexType::make_type("LImpl;"));
  impl_creator.set_super(type::java_lang_Object());
  impl_creator.add_interface(i_cls->get_type());
  auto* impl_cls = impl_creator.create();

  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LA;.t:I", &a_creator);
  create_field_with_zero_value("LA;.Y:I", &a_creator,
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LA;.<clinit>:()V"
     (
      (sget "LImpl;.X:I")
      (move-result-pseudo v0)
      (sput v0 "LA;.t:I")
      (const v1 5)
      (sput v1 "LA;.Y:I")
      (return-void)
     )
    )
  )"));
  auto* a_cls = a_creator.create();
  auto expected =
      assembler::ircode_from_string(assembler::to_string(i_clinit->get_code()));

  run({i_cls, impl_cls, a_cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
  ASSERT_EQ(i_cls->get_clinit(), i_clinit);
  EXPECT_CODE_EQ(i_clinit->get_code(), expected.get());
}

TEST_F(FinalInlineTest, inheritedInstanceFieldReadThroughSubclassIsADep) {
  // Java:
  //   class Base { final int f; Base() { f = 7; } }
  //   class Sub extends Base {}
  //   class Foo { final int g; Foo(Sub s) { g = s.f; } int getG() { return g; }
  //   }
  // `s.f` reads Base.f, so Foo's constructor is analyzed after Base's and
  // knows that g is 7.
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_field(DexField::make_field("LBase;.f:I")
                             ->make_concrete(ACC_PUBLIC | ACC_FINAL));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 7)
      (iput v1 v0 "LBase;.f:I")
      (return-void)
     )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(base->get_type());
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LSub;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LBase;.<init>:()V")
      (return-void)
     )
    )
  )"));
  auto* sub = sub_creator.create();

  m_cc->add_field(
      DexField::make_field("LFoo;.g:I")->make_concrete(ACC_PUBLIC | ACC_FINAL));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LSub;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (iget v1 "LSub;.f:I")
      (move-result-pseudo v2)
      (iput v2 v0 "LFoo;.g:I")
      (return-void)
     )
    )
  )"));
  auto* get_g = assembler::method_from_string(R"(
    (method (public) "LFoo;.getG:()I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.g:I")
      (move-result-pseudo v1)
      (return v1)
     )
    )
  )");
  m_cc->add_method(get_g);
  auto* cls = m_cc->create();
  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 7)
      (return v1)
    )
  )");

  // Foo comes first, so the old order analyzed it before Base.
  run({cls, sub, base}, nullptr);

  EXPECT_CODE_EQ(get_g->get_code(), expected.get());
}

TEST_F(FinalInlineTest, initDepsLevels) {
  // B's <init> reads a field of A, C's reads fields of B and A, and E and F
  // read each other's fields. D reads none. F's read of E closes the cycle, so
  // F comes first.
  auto make_class = [](const char* name,
                       const std::vector<const char*>& reads) {
    std::string type = std::string("L") + name + ";";
    ClassCreator creator(DexType::make_type(type));
    creator.set_super(type::java_lang_Object());
    creator.add_field(DexField::make_field(type + ".x:I")
                          ->make_concrete(ACC_PUBLIC | ACC_FINAL));
    std::string body = "(load-param-object v0)\n";
    for (const auto* read : reads) {
      body += std::string("(iget v0 \"L") + read + ";.x:I\")\n";
      body += "(move-result-pseudo v1)\n";
    }
    body += "(return-void)";
    creator.add_method(
        assembler::method_from_string("(method (public constructor) \"" + type +
                                      ".<init>:()V\" (" + body + "))"));
    return creator.create();
  };
  auto* a = make_class("A", {});
  auto* b = make_class("B", {"A"});
  auto* c = make_class("C", {"B", "A"});
  auto* d = make_class("D", {});
  auto* e = make_class("E", {"F"});
  auto* f = make_class("F", {"E"});
  Scope scope{c, e, f, d, b, a};

  size_t possible_cycles = 0;
  EXPECT_EQ(init_deps::group_by_init_deps(scope, possible_cycles),
            (std::vector<Scope>{{a, f, d}, {b, e}, {c}}));
  EXPECT_EQ(possible_cycles, 1);
}

// Initializing `LSub;` first initializes its superclass `LBase;`, whose
// initializer calls `copy`, which copies `LSub;.x` into `seen`. ART installs
// the encoded values of `LSub;` only after that, so `copy` reads 0 whatever
// the encoded value of `x` is: `x` can be encoded as 5, but the read in `copy`
// must stay. If `LBase;` is initialized first, the read starts initializing
// `LSub;`, which finishes before the read returns 5.
TEST_F(FinalInlineTest, staticFinalReadBySuperclassInitializerEncodedButKept) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBase;.seen:I", &base_creator);
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LBase;.copy:()V")
        (return-void)
      )
    )
  )"));
  auto* copy = assembler::method_from_string(R"(
    (method (public static) "LBase;.copy:()V"
      (
        (sget "LSub;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LBase;.seen:I")
        (return-void)
      )
    )
  )");
  base_creator.add_method(copy);
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(DexType::make_type("LBase;"));
  auto* field_x = create_field_with_zero_value(
      "LSub;.x:I", &sub_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LSub;.<clinit>:()V"
      (
        (const v0 5)
        (sput v0 "LSub;.x:I")
        (return-void)
      )
    )
  )"));
  auto* sub = sub_creator.create();
  auto expected_copy =
      assembler::ircode_from_string(assembler::to_string(copy->get_code()));

  run({base, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 5);
  EXPECT_CODE_EQ(copy->get_code(), expected_copy.get());
}

// Initializing `LSub;` first runs the initializer of its superinterface `LI;`,
// which declares a default method and copies `LSub;.F` into `seen`. ART
// installs the encoded values of `LSub;` only after that, so the copy reads 0,
// not the encoded 3, and the read must stay. (`LSub;` has no initializer.)
TEST_F(FinalInlineTest, staticFinalReadBeforeItsEncodedValueIsInstalledKept) {
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());
  auto* field_seen = create_field_with_zero_value("LI;.seen:I", &i_creator);
  i_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LI;.<clinit>:()V"
      (
        (sget "LSub;.F:I")
        (move-result-pseudo v0)
        (sput v0 "LI;.seen:I")
        (return-void)
      )
    )
  )"));
  i_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LI;.defaultMethod:()V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )"));
  auto* i_cls = i_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(type::java_lang_Object());
  sub_creator.add_interface(DexType::make_type("LI;"));
  auto* field_f = create_field_with_zero_value(
      "LSub;.F:I", &sub_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  field_f->get_static_value()->value(3);
  auto* sub = sub_creator.create();

  run({i_cls, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_seen->get_static_value()->value(), 0);
  ASSERT_NE(i_cls->get_clinit(), nullptr);
  EXPECT_NE(assembler::to_string(i_cls->get_clinit()->get_code())
                .find("(sget \"LSub;.F:I\")"),
            std::string::npos);
}

// As above, but `LSub;` has an initializer, which does not write `F`.
TEST_F(FinalInlineTest,
       staticFinalReadBeforeItsEncodedValueIsInstalledInClassWithClinitKept) {
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());
  auto* field_seen = create_field_with_zero_value("LI;.seen:I", &i_creator);
  i_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LI;.<clinit>:()V"
      (
        (sget "LSub;.F:I")
        (move-result-pseudo v0)
        (sput v0 "LI;.seen:I")
        (return-void)
      )
    )
  )"));
  i_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LI;.defaultMethod:()V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )"));
  auto* i_cls = i_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(type::java_lang_Object());
  sub_creator.add_interface(DexType::make_type("LI;"));
  auto* field_f = create_field_with_zero_value(
      "LSub;.F:I", &sub_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  field_f->get_static_value()->value(3);
  create_field_with_zero_value("LSub;.g:I", &sub_creator);
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LSub;.<clinit>:()V"
      (
        (const v0 1)
        (sput v0 "LSub;.g:I")
        (return-void)
      )
    )
  )"));
  auto* sub = sub_creator.create();

  run({i_cls, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_seen->get_static_value()->value(), 0);
  ASSERT_NE(i_cls->get_clinit(), nullptr);
  EXPECT_NE(assembler::to_string(i_cls->get_clinit()->get_code())
                .find("(sget \"LSub;.F:I\")"),
            std::string::npos);
}

// Java:
//   class Foo {
//     static final int x;
//     static { helper(); x = 5; }
//     static int helper() { return x; }
//   }
// `helper` runs before `x` is written and returns 0, so its read of `x` must
// not become 5, the value at the end of `<clinit>`, and `x` stays unencoded.
TEST_F(FinalInlineTest, staticFinalReadWhileItsClassInitializerRunsKept) {
  auto* field_x = create_field_with_zero_value(
      "LFoo;.x:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (invoke-static () "LFoo;.helper:()I")
        (const v0 5)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  auto* helper = assembler::method_from_string(R"(
    (method (public static) "LFoo;.helper:()I"
      (
        (sget "LFoo;.x:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )");
  m_cc->add_method(helper);
  auto* cls = m_cc->create();
  auto expected_helper =
      assembler::ircode_from_string(assembler::to_string(helper->get_code()));

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
  EXPECT_CODE_EQ(helper->get_code(), expected_helper.get());
}

// Where `LFoo;.<clinit>` writes its final field, relative to the instruction
// that runs the code reading it.
enum class WriteTiming {
  ReadBeforeWrite,
  WriteBeforeRead,
};

class FinalInlineWriteTimingTest
    : public FinalInlineTest,
      public ::testing::WithParamInterface<WriteTiming> {
 protected:
  // Joins `trigger`, which runs the reading code, and `write` in the order
  // the parameter names.
  std::string in_param_order(const std::string& trigger,
                             const std::string& write) const {
    return GetParam() == WriteTiming::ReadBeforeWrite ? trigger + write
                                                      : write + trigger;
  }
};

// Java:
//   class Foo {
//     static final int X;
//     static {
//       int unused = Bar.y;  // WriteBeforeRead: after `X = 5;`
//       X = 5;
//     }
//   }
//   class Bar {
//     static int y;
//     static { observe(); }
//     static void observe() { Log.v(Foo.X); }
//   }
// A class initializer that `LFoo;.<clinit>` starts runs inside it. Started
// before the write, `observe` reads 0, so its read of `X` must not become 5.
// Started after the write, `observe` reads 5 in either initialization order,
// so its read becomes 5. `X` stays unencoded either way.
// Exercises L22.
TEST_P(FinalInlineWriteTimingTest,
       staticFinalReadByClassInitializerItsInitializerStarts) {
  auto* field_x = create_field_with_zero_value(
      "LFoo;.X:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(
      R"((method (public static constructor) "LFoo;.<clinit>:()V" ()" +
      in_param_order(R"(
        (sget "LBar;.y:I")
        (move-result-pseudo v0)
      )",
                     R"(
        (const v0 5)
        (sput v0 "LFoo;.X:I")
      )") +
      R"(
        (return-void)
      ))
  )"));
  auto* foo = m_cc->create();

  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.y:I", &bar_creator);
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBar;.<clinit>:()V"
      (
        (invoke-static () "LBar;.observe:()V")
        (return-void)
      )
    )
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LBar;.observe:()V"
      (
        (sget "LFoo;.X:I")
        (move-result-pseudo v0)
        (invoke-static (v0) "LLog;.v:(I)V")
        (return-void)
      )
    )
  )");
  bar_creator.add_method(observe);
  auto* bar = bar_creator.create();
  auto expected_observe = GetParam() == WriteTiming::ReadBeforeWrite
                              ? assembler::ircode_from_string(
                                    assembler::to_string(observe->get_code()))
                              : assembler::ircode_from_string(R"(
    (
      (const v0 5)
      (invoke-static (v0) "LLog;.v:(I)V")
      (return-void)
    )
  )");

  run({foo, bar}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
  EXPECT_CODE_EQ(observe->get_code(), expected_observe.get());
}

// `LFoo;.<clinit>` calls `observe` only after it assigns 5 to the final field
// `X`, so every read of `X` sees 5 and the read in `observe` becomes 5.
TEST_F(FinalInlineTest, staticFinalReadAfterItsInitializerWritesItInlined) {
  create_field_with_zero_value("LFoo;.X:I", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (const v0 5)
        (sput v0 "LFoo;.X:I")
        (invoke-static () "LFoo;.observe:()V")
        (return-void)
      )
    )
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LFoo;.observe:()V"
      (
        (sget "LFoo;.X:I")
        (move-result-pseudo v0)
        (invoke-static (v0) "LLog;.v:(I)V")
        (return-void)
      )
    )
  )");
  m_cc->add_method(observe);
  auto* cls = m_cc->create();
  auto expected_observe = assembler::ircode_from_string(R"(
    (
      (const v0 5)
      (invoke-static (v0) "LLog;.v:(I)V")
      (return-void)
    )
  )");

  run({cls}, /* xstores */ nullptr);

  EXPECT_CODE_EQ(observe->get_code(), expected_observe.get());
}

// `LFoo;.<clinit>` calls the native method `nativeNoop` twice before it
// assigns 5 to `x`. The first call finalizes `nativeNoop`; the second reads
// its summary, which must exist for a method without code. A native method
// may read any field, so `x` is not encoded.
TEST_F(FinalInlineTest, nativeCalleeCalledTwiceInClassInitializerNotEncoded) {
  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (invoke-static () "LFoo;.nativeNoop:()V")
        (invoke-static () "LFoo;.nativeNoop:()V")
        (const v0 5)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  auto* native = DexMethod::make_method("LFoo;.nativeNoop:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_NATIVE,
                                     /* is_virtual */ false);
  m_cc->add_method(native);
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// Java:
//   // `LibListener` is not defined, so `onEvent`'s targets are unknown.
//   interface Listener extends LibListener, Known {}
//   class Impl implements Listener {
//     public void onEvent() { Bar.seen = Foo.y; }
//   }
//   class Foo {
//     static final int y;
//     static {
//       Listener l = new Impl();
//       l.onEvent();  // WriteBeforeRead: after `y = 5;`
//       y = 5;
//     }
//   }
// The `<clinit>` calls code whose target is unknown, which may run anything, so
// `y` stays unencoded either way. Called before the write, that code may read
// every field of `LFoo;` and see 0, so reads of `y` outside the `<clinit>` keep
// their `sget`. Called after the write, every such read sees 5 and becomes 5.
TEST_P(FinalInlineWriteTimingTest,
       staticFinalReadByUnknownCalleeOfItsClassInitializer) {
  ClassCreator listener_cc(DexType::make_type("LListener;"));
  listener_cc.set_super(type::java_lang_Object());
  listener_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  listener_cc.add_interface(DexType::make_type("LLibListener;"));
  listener_cc.add_interface(DexType::make_type("LKnown;"));
  ClassCreator known_cc(DexType::make_type("LKnown;"));
  known_cc.set_super(type::java_lang_Object());
  known_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  known_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LKnown;.onEvent:()V"
     (
      (load-param-object v0)
      (return-void)
     )
    )
  )"));
  ClassCreator impl_cc(DexType::make_type("LImpl;"));
  impl_cc.set_super(type::java_lang_Object());
  impl_cc.add_interface(DexType::make_type("LListener;"));
  impl_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LImpl;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
     )
    )
  )"));
  auto* on_event = assembler::method_from_string(R"(
    (method (public) "LImpl;.onEvent:()V"
     (
      (load-param-object v0)
      (sget "LFoo;.y:I")
      (move-result-pseudo v1)
      (sput v1 "LBar;.seen:I")
      (return-void)
     )
    )
  )");
  impl_cc.add_method(on_event);
  ClassCreator bar_cc(DexType::make_type("LBar;"));
  bar_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.seen:I", &bar_cc);
  auto* field_y = create_field_with_zero_value(
      "LFoo;.y:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(
      R"((method (public static constructor) "LFoo;.<clinit>:()V" ()" +
      in_param_order(R"(
      (new-instance "LImpl;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LImpl;.<init>:()V")
      (invoke-interface (v0) "LListener;.onEvent:()V")
      )",
                     R"(
      (const v1 5)
      (sput v1 "LFoo;.y:I")
      )") +
      R"(
      (return-void)
     ))
  )"));
  auto* cls = m_cc->create();
  auto expected_on_event = GetParam() == WriteTiming::ReadBeforeWrite
                               ? assembler::ircode_from_string(
                                     assembler::to_string(on_event->get_code()))
                               : assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 5)
      (sput v1 "LBar;.seen:I")
      (return-void)
    )
  )");

  run({known_cc.create(), listener_cc.create(), impl_cc.create(),
       bar_cc.create(), cls},
      /* xstores */ nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 0);
  EXPECT_CODE_EQ(on_event->get_code(), expected_on_event.get());
}

INSTANTIATE_TEST_SUITE_P(WriteTiming,
                         FinalInlineWriteTimingTest,
                         ::testing::Values(WriteTiming::ReadBeforeWrite,
                                           WriteTiming::WriteBeforeRead),
                         [](const ::testing::TestParamInfo<WriteTiming>& info) {
                           switch (info.param) {
                           case WriteTiming::ReadBeforeWrite:
                             return "ReadBeforeWrite";
                           case WriteTiming::WriteBeforeRead:
                             return "WriteBeforeRead";
                           }
                           return "Unknown";
                         });

// `helper` runs before either final field is written but reads only `x`, so
// only `x` is kept; the read of `y` in `observe` still becomes 7.
TEST_F(FinalInlineTest, staticFinalNotReadWhileItsClassInitializerRunsInlined) {
  create_field_with_zero_value("LFoo;.x:I", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  create_field_with_zero_value("LFoo;.y:I", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (invoke-static () "LFoo;.helper:()I")
        (const v0 5)
        (sput v0 "LFoo;.x:I")
        (const v0 7)
        (sput v0 "LFoo;.y:I")
        (return-void)
      )
    )
  )"));
  auto* helper = assembler::method_from_string(R"(
    (method (public static) "LFoo;.helper:()I"
      (
        (sget "LFoo;.x:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )");
  m_cc->add_method(helper);
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LFoo;.observe:()V"
      (
        (sget "LFoo;.y:I")
        (move-result-pseudo v0)
        (invoke-static (v0) "LLog;.v:(I)V")
        (return-void)
      )
    )
  )");
  m_cc->add_method(observe);
  auto* cls = m_cc->create();
  auto expected_helper =
      assembler::ircode_from_string(assembler::to_string(helper->get_code()));
  auto expected_observe = assembler::ircode_from_string(R"(
    (
      (const v0 7)
      (invoke-static (v0) "LLog;.v:(I)V")
      (return-void)
    )
  )");

  run({cls}, /* xstores */ nullptr);

  EXPECT_CODE_EQ(helper->get_code(), expected_helper.get());
  EXPECT_CODE_EQ(observe->get_code(), expected_observe.get());
}

// As below, but `readX` is a native method excluded from optimization: it may
// also read `x`.
TEST_F(FinalInlineTest, fieldReadThroughNativeMethodNotOptimizedNotEncoded) {
  ClassCreator shim_creator(DexType::make_type("LShimNative;"));
  shim_creator.set_super(type::java_lang_Object());
  auto* read_x = DexMethod::make_method("LShimNative;.readX:()I")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_NATIVE,
                                     /* is_virtual */ false);
  read_x->rstate.set_no_optimizations();
  shim_creator.add_method(read_x);
  auto* shim = shim_creator.create();
  auto* field_x = create_field_with_zero_value(
      "LFoo;.x:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  create_field_with_zero_value("LFoo;.y:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (invoke-static () "LShimNative;.readX:()I")
      (move-result v0)
      (sput v0 "LFoo;.y:I")
      (const v0 5)
      (sput v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  run({shim, foo}, nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// `Shim.readX` is excluded from optimization, so the code it runs may read
// `x` although the code Redex sees does not. It runs before `x = 5`, so `x`
// keeps its encoded value 0 rather than being encoded as 5.
TEST_F(FinalInlineTest, fieldReadThroughMethodNotOptimizedNotEncoded) {
  auto* shim = assembler::class_from_string(R"(
    (class (public) "LShimRead;"
      (method (public static) "LShimRead;.readX:()I"
        (
          (const v0 0)
          (return v0)
        )
      )
    )
  )");
  shim->find_method_from_simple_deobfuscated_name("readX")
      ->rstate.set_no_optimizations();
  auto* field_x = create_field_with_zero_value(
      "LFoo;.x:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  create_field_with_zero_value("LFoo;.y:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (invoke-static () "LShimRead;.readX:()I")
      (move-result v0)
      (sput v0 "LFoo;.y:I")
      (const v0 5)
      (sput v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  run({shim, foo}, nullptr);

  EXPECT_EQ(field_x->get_static_value()->value(), 0);
}

// `Shim.call` is excluded from optimization because the code it runs may
// differ from the code Redex sees (here: none). At run time it may call
// `Foo.setX()`, so `x` is unknown after the call and `Y` is not folded.
TEST_F(FinalInlineTest, fieldWrittenThroughMethodNotOptimizedNotFolded) {
  auto* shim = assembler::class_from_string(R"(
    (class (public) "LShim;"
      (method (public static) "LShim;.call:()V"
        ((return-void)))
    )
  )");
  shim->find_method_from_simple_deobfuscated_name("call")
      ->rstate.set_no_optimizations();
  create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  auto* field_y = create_field_with_zero_value(
      "LFoo;.Y:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.setX:()V"
     (
      (const v0 7)
      (sput v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "LFoo;.x:I")
      (invoke-static () "LShim;.call:()V")
      (sget "LFoo;.x:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.Y:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  run({shim, foo}, nullptr);

  // The call may read any field, which keeps every field unencoded, so the
  // read of `x` after the call shows whether `x` was known there.
  ASSERT_NE(foo->get_clinit(), nullptr);
  EXPECT_NE(assembler::to_string(foo->get_clinit()->get_code())
                .find("(sget \"LFoo;.x:I\")"),
            std::string::npos);
  EXPECT_EQ(field_y->get_static_value()->value(), 0);
}

// Exercises L02: Redex assumes that a method of a class that
// is not part of the app runs no app code, but a call of one may dispatch to
// an override in the app:
//   enum Mode {
//     FAST { public String toString() { Foo.x = 2; return "fast"; } }
//   }
//   class Foo {
//     static int x;
//     static final int Y;
//     static { Mode m = Mode.FAST; x = 1; m.toString(); Y = x; }
//   }
// `Mode.toString` resolves to `Enum.toString`, of a class that is not part of
// the app, but the call runs the override, which writes 2 to `x`, so Y is not
// known to be 1.
TEST_F(FinalInlineTest, fieldWrittenByOverrideInTheAppNotFolded) {
  create_enum();

  ClassCreator mode_cc(DexType::make_type("LMode;"));
  mode_cc.set_super(type::java_lang_Enum());
  mode_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT | ACC_ENUM);
  mode_cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LMode;.<init>:(Ljava/lang/String;I)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
      (return-void)
     )
    )
  )"));
  ClassCreator fast_cc(DexType::make_type("LMode$1;"));
  fast_cc.set_super(DexType::make_type("LMode;"));
  fast_cc.set_access(ACC_FINAL | ACC_ENUM);
  fast_cc.add_method(assembler::method_from_string(R"(
    (method (constructor) "LMode$1;.<init>:()V"
     (
      (load-param-object v0)
      (const-string "FAST")
      (move-result-pseudo-object v1)
      (const v2 0)
      (invoke-direct (v0 v1 v2) "LMode;.<init>:(Ljava/lang/String;I)V")
      (return-void)
     )
    )
  )"));
  fast_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LMode$1;.toString:()Ljava/lang/String;"
     (
      (load-param-object v0)
      (const v1 2)
      (sput v1 "LFoo;.x:I")
      (const-string "fast")
      (move-result-pseudo-object v1)
      (return-object v1)
     )
    )
  )"));

  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  auto* field_y = create_field_with_zero_value(
      "LFoo;.Y:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (new-instance "LMode$1;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LMode$1;.<init>:()V")
      (const v0 1)
      (sput v0 "LFoo;.x:I")
      (invoke-virtual (v1) "LMode;.toString:()Ljava/lang/String;")
      (sget "LFoo;.x:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.Y:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  run({mode_cc.create(), fast_cc.create(), foo}, nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 0);
  // The read of `x` after the call still reads the field.
  bool reads_x = false;
  for (const auto& mie : InstructionIterable(foo->get_clinit()->get_code())) {
    reads_x = reads_x || (opcode::is_an_sget(mie.insn->opcode()) &&
                          mie.insn->get_field() == field_x);
  }
  EXPECT_TRUE(reads_x);
}

// Exercises L02: Redex assumes that a method of a class that is not part of the
// app runs no app code, so the effects of app code it runs may not happen:
//   class Foo {
//     static int x;
//     static final int Y;
//     static { Setter s = new Setter(); x = 1; Lib.call(s); Y = x; }
//   }
//   class Setter implements Runnable { public void run() { Foo.x = 2; } }
// `Lib.call` may run `Setter.run`, which writes 2 to `x`, but Y is folded to
// 1.
TEST_F(FinalInlineTest, fieldWrittenByCallbackFromExternalMethodFolded) {
  ClassCreator lib_creator(DexType::make_type("LLib;"));
  lib_creator.set_access(ACC_PUBLIC);
  lib_creator.set_super(type::java_lang_Object());
  lib_creator.set_external();
  auto* call = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LLib;.call:(Ljava/lang/Runnable;)V"));
  call->set_access(ACC_PUBLIC | ACC_STATIC);
  call->set_virtual(false);
  call->set_external();
  lib_creator.add_method(call);
  lib_creator.create();

  ClassCreator setter_creator(DexType::make_type("LSetter;"));
  setter_creator.set_super(type::java_lang_Object());
  setter_creator.add_interface(DexType::make_type("Ljava/lang/Runnable;"));
  setter_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LSetter;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
     )
    )
  )"));
  setter_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LSetter;.run:()V"
     (
      (load-param-object v1)
      (const v0 2)
      (sput v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* setter = setter_creator.create();

  create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  auto* field_y = create_field_with_zero_value(
      "LFoo;.Y:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (new-instance "LSetter;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LSetter;.<init>:()V")
      (const v0 1)
      (sput v0 "LFoo;.x:I")
      (invoke-static (v1) "LLib;.call:(Ljava/lang/Runnable;)V")
      (sget "LFoo;.x:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.Y:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  run({setter, foo}, nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 1);
}

// A native method of the app is app code: through JNI it may write
// any field that other code also writes, here `x`, which `reset` writes:
//   class Foo {
//     static int x;
//     static final int Y;
//     static { x = 1; Bar.update(); Y = x; }
//   }
//   class Bar {
//     static native void update();
//     static void reset() { Foo.x = 0; }
//   }
TEST_F(FinalInlineTest, fieldWrittenByNativeMethodOfTheAppNotFolded) {
  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  bar_creator.add_method(
      DexMethod::make_method("LBar;.update:()V")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_NATIVE,
                          /* is_virtual */ false));
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.reset:()V"
     (
      (const v0 0)
      (sput v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* bar = bar_creator.create();

  create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  auto* field_y = create_field_with_zero_value(
      "LFoo;.Y:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "LFoo;.x:I")
      (invoke-static () "LBar;.update:()V")
      (sget "LFoo;.x:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.Y:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  run({bar, foo}, nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 0);
}

// Java:
//   class Foo {
//     static int x;
//     static final int Y;
//     static {
//       x = 1;
//       Object lock = new Object();
//       long start = System.currentTimeMillis();
//       Y = x;
//     }
//     static void reset() { x = 0; }
//   }
// `Object.<init>` and `System.currentTimeMillis` run no app code, so they
// cannot write `x`, and Y is 1.
TEST_F(FinalInlineTest, fieldNotWrittenByCallsThatRunNoAppCodeKeepsItsValue) {
  create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  auto* field_y = create_field_with_zero_value(
      "LFoo;.Y:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "LFoo;.x:I")
      (new-instance "Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Ljava/lang/Object;.<init>:()V")
      (invoke-static () "Ljava/lang/System;.currentTimeMillis:()J")
      (move-result-wide v2)
      (sget "LFoo;.x:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.Y:I")
      (return-void)
     )
    )
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.reset:()V"
     (
      (const v0 0)
      (sput v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  run({foo}, nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 1);
}

// `LFoo;.<clinit>` reads `LBar;.y`, which runs `LBar;.<clinit>`, whose
// `helper` writes 7 to `LFoo;.x`. The following write of 0 to `x`, the
// encoded value, is not redundant: without it `x` would stay 7.
TEST_F(FinalInlineTest, writeAfterInitializerStartedBySgetKept) {
  auto* field_x = create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (sget "LBar;.y:I")
        (move-result-pseudo v0)
        (const v0 0)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  auto* foo = m_cc->create();

  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBar;.y:I", &bar_creator);
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBar;.<clinit>:()V"
      (
        (invoke-static () "LBar;.helper:()V")
        (return-void)
      )
    )
  )"));
  bar_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.helper:()V"
      (
        (const v0 7)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  auto* bar = bar_creator.create();

  run({foo, bar}, /* xstores */ nullptr);

  ASSERT_NE(foo->get_clinit(), nullptr);
  EXPECT_TRUE(writes_field(foo->get_clinit(), field_x));
}

// Java, after inlining `trigger()`:
//   class A {
//     static int x;
//     static final int Y;
//     static { Y = B.value + x; }   // was: Y = trigger() + x
//   }
//   class B {
//     static int value;
//     static { set(); }
//     static void set() { A.x = 7; value = 1; }
//   }
// When A is initialized first, reading `B.value` runs B's initializer, which
// writes 7 to `A.x` before A reads it. So Y is 8: `x` must not be folded to
// its encoded value 0. Writing `B.value`, a `new-instance` of B and an
// `init-class` of B, as inlining leaves behind, start B's initializer too.
enum class InitializerStart { Sget, Sput, NewInstance, InitClass };

class FinalInlineInitializerStartTest
    : public FinalInlineTest,
      public ::testing::WithParamInterface<InitializerStart> {};

namespace {

// The instructions of `LA;.<clinit>` that start `LB;.<clinit>` and leave a
// value in v0.
std::string start_b_initializer(InitializerStart start) {
  switch (start) {
  case InitializerStart::Sget:
    return R"(
        (sget "LB;.value:I")
        (move-result-pseudo v0)
    )";
  case InitializerStart::Sput:
    return R"(
        (const v0 1)
        (sput v0 "LB;.value:I")
    )";
  case InitializerStart::NewInstance:
    return R"(
        (new-instance "LB;")
        (move-result-pseudo-object v2)
        (const v0 1)
    )";
  case InitializerStart::InitClass:
    return R"(
        (init-class "LB;")
        (const v0 1)
    )";
  }
  not_reached();
}

} // namespace

TEST_P(FinalInlineInitializerStartTest,
       fieldWrittenByStartedInitializerNotFolded) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LA;.x:I", &a_creator);
  auto* field_y = create_field_with_zero_value(
      "LA;.Y:I", &a_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  a_creator.add_method(assembler::method_from_string(
      R"(
    (method (public static constructor) "LA;.<clinit>:()V"
      ()" +
      start_b_initializer(GetParam()) +
      R"(
        (sget "LA;.x:I")
        (move-result-pseudo v1)
        (add-int v0 v0 v1)
        (sput v0 "LA;.Y:I")
        (return-void)
      )
    )
  )"));
  auto* a_cls = a_creator.create();

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LB;.value:I", &b_creator);
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LB;.<clinit>:()V"
      (
        (invoke-static () "LB;.set:()V")
        (return-void)
      )
    )
  )"));
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LB;.set:()V"
      (
        (const v0 7)
        (sput v0 "LA;.x:I")
        (const v0 1)
        (sput v0 "LB;.value:I")
        (return-void)
      )
    )
  )"));
  auto* b_cls = b_creator.create();

  run({a_cls, b_cls}, /* xstores */ nullptr);

  ASSERT_NE(a_cls->get_clinit(), nullptr);
  EXPECT_NE(assembler::to_string(a_cls->get_clinit()->get_code())
                .find("(sget \"LA;.x:I\")"),
            std::string::npos);
  EXPECT_EQ(field_y->get_static_value()->value(), 0);
}

INSTANTIATE_TEST_SUITE_P(
    StartedBy,
    FinalInlineInitializerStartTest,
    ::testing::Values(InitializerStart::Sget,
                      InitializerStart::Sput,
                      InitializerStart::NewInstance,
                      InitializerStart::InitClass),
    [](const ::testing::TestParamInfo<InitializerStart>& info) {
      switch (info.param) {
      case InitializerStart::Sget:
        return "Sget";
      case InitializerStart::Sput:
        return "Sput";
      case InitializerStart::NewInstance:
        return "NewInstance";
      case InitializerStart::InitClass:
        return "InitClass";
      }
      return "Unknown";
    });

// B's initializer writes only its own field, so reading `B.value` leaves the
// tracked `x` alone: `Y = x` folds to 1. `reset` also writes `x`, so only what
// B's initializer may write, not the rule for fields that only A's initializer
// writes, keeps `x` known.
TEST_F(FinalInlineTest,
       fieldReadAfterInitializerWritingOnlyItsOwnFieldsFolded) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LA;.x:I", &a_creator);
  auto* field_y = create_field_with_zero_value(
      "LA;.Y:I", &a_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LA;.<clinit>:()V"
      (
        (const v0 1)
        (sput v0 "LA;.x:I")
        (sget "LB;.value:I")
        (move-result-pseudo v1)
        (sget "LA;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LA;.Y:I")
        (return-void)
      )
    )
  )"));
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LA;.reset:()V"
      (
        (const v0 5)
        (sput v0 "LA;.x:I")
        (return-void)
      )
    )
  )"));
  auto* a_cls = a_creator.create();

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LB;.value:I", &b_creator);
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LB;.<clinit>:()V"
      (
        (const v0 1)
        (sput v0 "LB;.value:I")
        (return-void)
      )
    )
  )"));
  auto* b_cls = b_creator.create();

  run({a_cls, b_cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 1);
}

// Reading `B.value` runs B's initializer, whose `set` writes 7 to `A.x`,
// before A writes 1 to it. Reading `B.other` then cannot run that initializer
// again, so `Y = x` folds to 1.
TEST_F(FinalInlineTest, fieldReadAfterInitializerStartedOnEveryPathFolded) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LA;.x:I", &a_creator);
  auto* field_y = create_field_with_zero_value(
      "LA;.Y:I", &a_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LA;.<clinit>:()V"
      (
        (sget "LB;.value:I")
        (move-result-pseudo v1)
        (const v0 1)
        (sput v0 "LA;.x:I")
        (sget "LB;.other:I")
        (move-result-pseudo v1)
        (sget "LA;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LA;.Y:I")
        (return-void)
      )
    )
  )"));
  auto* a_cls = a_creator.create();

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LB;.value:I", &b_creator);
  create_field_with_zero_value("LB;.other:I", &b_creator);
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LB;.<clinit>:()V"
      (
        (invoke-static () "LB;.set:()V")
        (return-void)
      )
    )
  )"));
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LB;.set:()V"
      (
        (const v0 7)
        (sput v0 "LA;.x:I")
        (return-void)
      )
    )
  )"));
  auto* b_cls = b_creator.create();

  run({a_cls, b_cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 1);
}

// As above, but A reads `B.value` only if `C.flag` is set:
//   static { if (C.flag != 0) { t = B.value; } x = 1; t = B.other; Y = x; }
// If `C.flag` is 0, reading `B.other` runs B's initializer, which writes 7 to
// `x` after A wrote 1, so `Y` is not known to be 1.
TEST_F(FinalInlineTest, fieldReadAfterInitializerStartedOnOneBranchNotFolded) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LA;.x:I", &a_creator);
  auto* field_y = create_field_with_zero_value(
      "LA;.Y:I", &a_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LA;.<clinit>:()V"
      (
        (sget "LC;.flag:I")
        (move-result-pseudo v2)
        (if-eqz v2 :join)
        (sget "LB;.value:I")
        (move-result-pseudo v1)
        (:join)
        (const v0 1)
        (sput v0 "LA;.x:I")
        (sget "LB;.other:I")
        (move-result-pseudo v1)
        (sget "LA;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LA;.Y:I")
        (return-void)
      )
    )
  )"));
  auto* a_cls = a_creator.create();

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LB;.value:I", &b_creator);
  create_field_with_zero_value("LB;.other:I", &b_creator);
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LB;.<clinit>:()V"
      (
        (invoke-static () "LB;.set:()V")
        (return-void)
      )
    )
  )"));
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LB;.set:()V"
      (
        (const v0 7)
        (sput v0 "LA;.x:I")
        (return-void)
      )
    )
  )"));
  auto* b_cls = b_creator.create();

  // C's only code sets `flag`, so its value is unknown in A's initializer.
  ClassCreator c_creator(DexType::make_type("LC;"));
  c_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LC;.flag:I", &c_creator);
  c_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LC;.set:(I)V"
      (
        (load-param v0)
        (sput v0 "LC;.flag:I")
        (return-void)
      )
    )
  )"));
  auto* c_cls = c_creator.create();

  run({a_cls, b_cls, c_cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 0);
  EXPECT_NE(assembler::to_string(a_cls->get_clinit()->get_code())
                .find("(sget \"LA;.x:I\")"),
            std::string::npos);
}

// Java, where `Sub` is initialized first, so that `A`'s initializer runs
// inside `Base`'s:
//   class Base { static { Helper.touchA(); } }
//   class Helper { static void touchA() { int t = A.x; } }
//   interface K { int k = W.set(); default void m() {} }
//   class W { static int set() { A.x = 7; return 0; } }
//   class Sub extends Base implements K { static int b; }
//   class A {
//     static int x;
//     static final int Y;
//     static { int t = Sub.b; x = 1; t = K.k; Y = x; }
//   }
// Initializing `Sub` runs `Base`'s initializer before `K`'s. When `A`'s
// initializer reads `Sub.b`, `Sub` is already being initialized, so the read
// starts nothing, and `K` has not started yet. Reading `K.k` then runs `K`'s
// initializer, which writes 7 to `x`, so `Y` is 7, not 1.
TEST_F(FinalInlineTest,
       superinterfaceOfClassBeingInitializedNotAssumedStarted) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LA;.x:I", &a_creator);
  auto* field_y = create_field_with_zero_value(
      "LA;.Y:I", &a_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LA;.<clinit>:()V"
      (
        (sget "LSub;.b:I")
        (move-result-pseudo v1)
        (const v0 1)
        (sput v0 "LA;.x:I")
        (sget "LK;.k:I")
        (move-result-pseudo v1)
        (sget "LA;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LA;.Y:I")
        (return-void)
      )
    )
  )"));
  auto* a_cls = a_creator.create();

  ClassCreator helper_creator(DexType::make_type("LHelper;"));
  helper_creator.set_super(type::java_lang_Object());
  helper_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LHelper;.touchA:()V"
      (
        (sget "LA;.x:I")
        (move-result-pseudo v0)
        (return-void)
      )
    )
  )"));
  auto* helper = helper_creator.create();

  ClassCreator w_creator(DexType::make_type("LW;"));
  w_creator.set_super(type::java_lang_Object());
  w_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LW;.set:()I"
      (
        (const v0 7)
        (sput v0 "LA;.x:I")
        (const v0 0)
        (return v0)
      )
    )
  )"));
  auto* w_cls = w_creator.create();

  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LHelper;.touchA:()V")
        (return-void)
      )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator k_creator(DexType::make_type("LK;"));
  k_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  k_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LK;.k:I", &k_creator,
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  k_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LK;.<clinit>:()V"
      (
        (invoke-static () "LW;.set:()I")
        (move-result v0)
        (sput v0 "LK;.k:I")
        (return-void)
      )
    )
  )"));
  k_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LK;.m:()V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )"));
  auto* k_cls = k_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(DexType::make_type("LBase;"));
  sub_creator.add_interface(DexType::make_type("LK;"));
  create_field_with_zero_value("LSub;.b:I", &sub_creator);
  auto* sub = sub_creator.create();

  run({a_cls, helper, w_cls, base, k_cls, sub}, /* xstores */ nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 0);
}

// Java-like:
//   class A {
//     static int f;
//     static final int SEEN;
//     static { C.holder = new A(); f = 1; new B(); SEEN = f; }
//     static void bump() {}
//   }
//   class B { static { init(); } static void init() { A.bump(); A.f = 2; } }
//   class C { static A holder; static int count = 1; }
// When A is initialized first, `new B()` runs B's initializer, which writes 2
// to `A.f` after A wrote 1, so `SEEN` is 2, not 1. B's initializer writes `f`
// through `init` so that A and B do not depend on each other's initializer,
// which would keep both from being optimized.
TEST_F(FinalInlineTest,
       fieldWrittenByInitializerThatNewInstanceStartsNotFolded) {
  ClassCreator c_creator(DexType::make_type("LC;"));
  c_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LC;.count:I", &c_creator);
  c_creator.add_field(DexField::make_field("LC;.holder:LA;")
                          ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  c_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LC;.<clinit>:()V"
      (
        (const v0 1)
        (sput v0 "LC;.count:I")
        (return-void)
      )
    )
  )"));
  auto* c_cls = c_creator.create();

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LB;.<clinit>:()V"
      (
        (invoke-static () "LB;.init:()V")
        (return-void)
      )
    )
  )"));
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LB;.init:()V"
      (
        (invoke-static () "LA;.bump:()V")
        (const v0 2)
        (sput v0 "LA;.f:I")
        (return-void)
      )
    )
  )"));
  b_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LB;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (return-void)
      )
    )
  )"));
  auto* b_cls = b_creator.create();

  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LA;.f:I", &a_creator);
  auto* field_seen = create_field_with_zero_value(
      "LA;.SEEN:I", &a_creator, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LA;.<clinit>:()V"
      (
        (new-instance "LA;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "LA;.<init>:()V")
        (sput-object v0 "LC;.holder:LA;")
        (const v1 1)
        (sput v1 "LA;.f:I")
        (new-instance "LB;")
        (move-result-pseudo-object v2)
        (invoke-direct (v2) "LB;.<init>:()V")
        (sget "LA;.f:I")
        (move-result-pseudo v1)
        (sput v1 "LA;.SEEN:I")
        (return-void)
      )
    )
  )"));
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LA;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (return-void)
      )
    )
  )"));
  a_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LA;.bump:()V"
      (
        (return-void)
      )
    )
  )"));
  auto* a_cls = a_creator.create();

  run({c_cls, b_cls, a_cls}, /* xstores */ nullptr);

  EXPECT_EQ(field_seen->get_static_value()->value(), 0);
}

// Java-like:
//   abstract class Abs {
//     static int f;
//     static { set(); }
//     static void set() { Foo.x = 7; }
//   }
//   class Foo {
//     static int x;
//     static final int Y;
//     static {
//       try { new Abs(); } catch (Throwable t) {}  // throws InstantiationError
//       x = 1;
//       int unused = Abs.f;  // runs Abs's initializer: x = 7
//       Y = x;
//     }
//   }
// `new-instance` of an abstract class throws before it starts the class's
// initializer, so the read of `Abs.f` still runs it and `Y` is 7, not 1. The
// analysis needs no rule for abstract classes: on the handler's path the
// `new-instance` did not complete, so it does not count as having started
// the initializer.
TEST_F(FinalInlineTest, abstractNewInstanceDoesNotStartInitializer) {
  ClassCreator abs_creator(DexType::make_type("LAbs;"));
  abs_creator.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  abs_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LAbs;.f:I", &abs_creator);
  abs_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LAbs;.<clinit>:()V"
      (
        (invoke-static () "LAbs;.set:()V")
        (return-void)
      )
    )
  )"));
  abs_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LAbs;.set:()V"
      (
        (const v0 7)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  auto* abs = abs_creator.create();

  create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  auto* field_y = create_field_with_zero_value(
      "LFoo;.Y:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (.try_start t)
        (new-instance "LAbs;")
        (move-result-pseudo-object v1)
        (.try_end t)
        (:after)
        (const v0 1)
        (sput v0 "LFoo;.x:I")
        (sget "LAbs;.f:I")
        (move-result-pseudo v2)
        (sget "LFoo;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LFoo;.Y:I")
        (return-void)
        (.catch (t))
        (move-exception v3)
        (goto :after)
      )
    )
  )"));
  auto* foo = m_cc->create();

  run({abs, foo}, /* xstores */ nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 0);
}

// Java-like:
//   class Base {
//     static int f;
//     static { set(); }
//     static void set() { Foo.x = 7; }
//   }
//   class Child extends Base {}
//   class Foo {
//     static int x;
//     static final int Y;
//     static {
//       try { new Child(); } catch (Throwable t) {}
//       x = 1;
//       int unused = Base.f;
//       Y = x;
//     }
//   }
// `new Child()` may throw before it starts any initializer, for example when
// `Child` fails to link at run time, so on the handler's path the read of
// `Base.f` may still run `Base`'s initializer and `Y` may be 7, not 1. The
// test needs only the exception edge, not a class that fails to link.
TEST_F(FinalInlineTest, newInstanceThatThrowsMayNotStartSuperclassInitializer) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBase;.f:I", &base_creator);
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LBase;.<clinit>:()V"
      (
        (invoke-static () "LBase;.set:()V")
        (return-void)
      )
    )
  )"));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LBase;.set:()V"
      (
        (const v0 7)
        (sput v0 "LFoo;.x:I")
        (return-void)
      )
    )
  )"));
  base_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (return-void)
      )
    )
  )"));
  auto* base = base_creator.create();

  ClassCreator child_creator(DexType::make_type("LChild;"));
  child_creator.set_super(DexType::make_type("LBase;"));
  child_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LChild;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "LBase;.<init>:()V")
        (return-void)
      )
    )
  )"));
  auto* child = child_creator.create();

  create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  auto* field_y = create_field_with_zero_value(
      "LFoo;.Y:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (.try_start t)
        (new-instance "LChild;")
        (move-result-pseudo-object v1)
        (invoke-direct (v1) "LChild;.<init>:()V")
        (.try_end t)
        (:after)
        (const v0 1)
        (sput v0 "LFoo;.x:I")
        (sget "LBase;.f:I")
        (move-result-pseudo v2)
        (sget "LFoo;.x:I")
        (move-result-pseudo v0)
        (sput v0 "LFoo;.Y:I")
        (return-void)
        (.catch (t))
        (move-exception v3)
        (goto :after)
      )
    )
  )"));
  auto* foo = m_cc->create();

  run({base, child, foo}, /* xstores */ nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 0);
}

// Java:
//   class Foo {
//     static int x;
//     static final int Y;
//     static { x = 1; Helper.touch(); Y = x; }
//     static void reset() { x = 0; }
//   }
//   class Helper { static int z; static void touch() { z = 3; } }
// `x` is written outside its initializer, but not by `Helper.touch`, so Y is 1.
TEST_F(FinalInlineTest, fieldNotWrittenByCalleeKeepsItsValue) {
  ClassCreator helper_creator(DexType::make_type("LHelper;"));
  helper_creator.set_super(type::java_lang_Object());
  create_field_with_zero_value("LHelper;.z:I", &helper_creator);
  helper_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LHelper;.touch:()V"
     (
      (const v0 3)
      (sput v0 "LHelper;.z:I")
      (return-void)
     )
    )
  )"));
  auto* helper = helper_creator.create();

  create_field_with_zero_value("LFoo;.x:I", m_cc.get());
  auto* field_y = create_field_with_zero_value(
      "LFoo;.Y:I", m_cc.get(), ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "LFoo;.x:I")
      (invoke-static () "LHelper;.touch:()V")
      (sget "LFoo;.x:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.Y:I")
      (return-void)
     )
    )
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.reset:()V"
     (
      (const v0 0)
      (sput v0 "LFoo;.x:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  run({helper, foo}, nullptr);

  EXPECT_EQ(field_y->get_static_value()->value(), 1);
}

namespace {

// Java, before inlining:
//   class M { int x; M() { x = 1; } M(boolean unused) {} }
//   class T extends M { T() { super(false); } }
//   static int read(T t) { return t.x; }
// `M(boolean)` implicitly calls `Object`'s constructor on `this`. With the
// inliner's `relaxed_init_inline` option, Redex may inline `M(boolean)` at
// any call site, not only at a `this(...)` call in another constructor of
// `M`. The caller then calls `Object`'s constructor directly. Once
// `M(boolean)` is inlined into its last caller and deleted, `M()` is the only
// constructor `M` has, but it runs for no `T`, whose `x` stays 0. `t_ctor` is
// `T`'s constructor and `extra` holds any further classes.
struct SkippedConstructorClasses {
  Scope scope;
  DexMethod* read;
};

SkippedConstructorClasses create_classes_with_skipped_constructor(
    const char* t_ctor, std::vector<DexClass*> extra = {}) {
  ClassCreator m_creator(DexType::make_type("LM;"));
  m_creator.set_super(type::java_lang_Object());
  m_creator.add_field(
      DexField::make_field("LM;.x:I")->make_concrete(ACC_PUBLIC));
  m_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LM;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LM;.x:I")
      (return-void)
     )
    )
  )"));
  ClassCreator t_creator(DexType::make_type("LT;"));
  t_creator.set_super(DexType::make_type("LM;"));
  t_creator.add_method(assembler::method_from_string(t_ctor));
  ClassCreator user_creator(DexType::make_type("LUser;"));
  user_creator.set_super(type::java_lang_Object());
  auto* read = assembler::method_from_string(R"(
    (method (public static) "LUser;.read:(LT;)I"
     (
      (load-param-object v0)
      (iget v0 "LM;.x:I")
      (move-result-pseudo v1)
      (return v1)
     )
    )
  )");
  user_creator.add_method(read);
  Scope scope{m_creator.create(), t_creator.create(), user_creator.create()};
  scope.insert(scope.end(), extra.begin(), extra.end());
  return {std::move(scope), read};
}

} // namespace

// `T()` calls `Object`'s constructor directly, as left by inlining
// `M(boolean)`, so `M()` runs for no `T`.
TEST_F(FinalInlineTest,
       constructorSkippingAnAncestorConstructorBlocksInference) {
  auto [scope, read] = create_classes_with_skipped_constructor(R"(
    (method (public constructor) "LT;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
     )
    )
  )");
  auto expected =
      assembler::ircode_from_string(assembler::to_string(read->get_code()));

  run(scope, nullptr);

  EXPECT_CODE_EQ(read->get_code(), expected.get());
}

// `make` creates a `T` and calls `Object`'s constructor on it, as left by
// inlining `T()` and then `M(boolean)` into it, so neither `T()` nor `M()` runs
// for that `T`.
TEST_F(FinalInlineTest,
       relaxedInitSkippingAnAncestorConstructorBlocksInference) {
  ClassCreator factory_creator(DexType::make_type("LFactory;"));
  factory_creator.set_super(type::java_lang_Object());
  factory_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LFactory;.make:()LT;"
     (
      (new-instance "LT;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-object v0)
     )
    )
  )"));
  auto [scope, read] = create_classes_with_skipped_constructor(
      R"(
    (method (public constructor) "LT;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LM;.<init>:()V")
      (return-void)
     )
    )
  )",
      {factory_creator.create()});
  auto expected =
      assembler::ircode_from_string(assembler::to_string(read->get_code()));

  run(scope, nullptr);

  EXPECT_CODE_EQ(read->get_code(), expected.get());
}

namespace {

DexClass* create_class_with_methods(const char* type,
                                    DexType* super,
                                    const std::vector<const char*>& methods) {
  ClassCreator creator(DexType::make_type(type));
  creator.set_super(super);
  for (const auto* method : methods) {
    creator.add_method(assembler::method_from_string(method));
  }
  return creator.create();
}

} // namespace

// `B` extends `A`, and `C` and `D` extend `B`. `C()` calls `A`'s constructor
// on `this`, so no `B` constructor runs for a `C`. `make` calls `A`'s
// constructor on a new `D`, so neither `D`'s nor `B`'s constructors run for it.
// Every other constructor calls a constructor of its own class or of its
// direct superclass on `this`, and `make` also calls `A`'s constructor on a new
// `A`. These calls skip nothing.
TEST_F(FinalInlineTest, classesWithSkippedConstructors) {
  auto* a = create_class_with_methods("LA;", type::java_lang_Object(), {R"(
    (method (public constructor) "LA;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)))
  )"});
  auto* b = create_class_with_methods("LB;", a->get_type(),
                                      {R"(
    (method (public constructor) "LB;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (return-void)))
  )",
                                       R"(
    (method (public constructor) "LB;.<init>:(I)V"
     ((load-param-object v0)
      (load-param v1)
      (invoke-direct (v0) "LB;.<init>:()V")
      (return-void)))
  )"});
  auto* c = create_class_with_methods("LC;", b->get_type(), {R"(
    (method (public constructor) "LC;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (return-void)))
  )"});
  auto* d = create_class_with_methods("LD;", b->get_type(), {R"(
    (method (public constructor) "LD;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "LB;.<init>:()V")
      (return-void)))
  )"});
  auto* factory =
      create_class_with_methods("LFactory;", type::java_lang_Object(), {R"(
    (method (public static) "LFactory;.make:()LD;"
     ((new-instance "LD;")
      (move-result-pseudo-object v0)
      (move-object v1 v0)
      (invoke-direct (v1) "LA;.<init>:()V")
      (new-instance "LA;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2) "LA;.<init>:()V")
      (return-object v0)))
  )"});
  const Scope scope{a, b, c, d, factory};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  const auto skipped =
      constant_propagation::gather_classes_with_skipped_constructors(scope);

  EXPECT_EQ(skipped.size(), 2u);
  EXPECT_EQ(skipped.count(a->get_type()), 0u);
  EXPECT_EQ(skipped.count(b->get_type()), 1u);
  EXPECT_EQ(skipped.count(d->get_type()), 1u);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
}

// A constructor call that resolves to no constructor of an ancestor skips the
// object's class and all its superclasses in scope, but never java.lang.Object,
// even when Object is defined.
TEST_F(FinalInlineTest, unresolvedConstructorCallSkipsEveryClass) {
  create_object_class();
  auto* a = create_class_with_methods("LA;", type::java_lang_Object(), {R"(
    (method (public constructor) "LA;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)))
  )"});
  auto* b = create_class_with_methods("LB;", a->get_type(), {R"(
    (method (public constructor) "LB;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (return-void)))
  )"});
  auto* factory =
      create_class_with_methods("LFactory;", type::java_lang_Object(), {R"(
    (method (public static) "LFactory;.make:()LB;"
     ((new-instance "LB;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LMissing;.<init>:()V")
      (return-object v0)))
  )"});
  const Scope scope{a, b, factory};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  const auto skipped =
      constant_propagation::gather_classes_with_skipped_constructors(scope);

  EXPECT_EQ(skipped.size(), 2u);
  EXPECT_EQ(skipped.count(a->get_type()), 1u);
  EXPECT_EQ(skipped.count(b->get_type()), 1u);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
}

TEST_F(FinalInlineTest,
       superclassConstructorCallbackWithoutReadAllowsInference) {
  // Like overrideCalledBySuperclassConstructorBlocksInference, but
  // Foo.onCreate() does not read count, so every read of count sees 7.
  auto* base = create_base_calling_on_create();
  m_cc->set_super(base->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* on_create = assembler::method_from_string(R"(
    (method (public) "LFoo;.onCreate:()V"
      ((load-param-object v0)
       (const v1 1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(on_create);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({base, cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, externalSuperclassConstructorCallbackBlocksInference) {
  // class Foo extends ExtBase {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public void hook() { observed = count; }
  // }
  // ExtBase is an external class whose constructor may call hook(), where count
  // is still 0.
  auto* ext = create_external_base();

  m_cc->set_super(ext->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LFoo;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(hook);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(hook->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(hook->get_code()), original);
}

TEST_F(FinalInlineTest,
       externalSuperclassConstructorWithoutOverrideBlocksInference) {
  // class Foo extends ExtBase {
  //   final int count;
  //   Foo() { super(); count = 7; }
  // }
  // Foo overrides no method of ExtBase and passes no argument to its
  // constructor. ExtBase(), an external constructor, still receives the object
  // and may store it before count is set, so every read of count keeps its
  // iget.
  auto* ext = create_external_base();
  m_cc->set_super(ext->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest,
       externalConstructorReachedThroughAppSuperclassBlocksInference) {
  // class AppBase extends ExtBase { AppBase() { super(); } }
  // class Foo extends AppBase {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public void hook() { observed = count; }
  // }
  // ExtBase's constructor may call hook(), where count is still 0. It runs
  // from AppBase(), which receives the object only as a superclass instance.
  auto* ext = create_external_base();
  auto* app_base_type = DexType::make_type("LAppBase;");
  ClassCreator app_base_cc(app_base_type);
  app_base_cc.set_super(ext->get_type());
  auto* appbase_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LAppBase;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (return-void)))
  )");
  app_base_cc.add_method(appbase_ctor);
  auto* app_base = app_base_cc.create();

  m_cc->set_super(app_base->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LAppBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LFoo;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(hook);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(hook->get_code());

  run({app_base, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(hook->get_code()), original);
}

// Creates the external class
//   public class ExtBase {
//     public static volatile ExtBase last;
//     public ExtBase() { last = this; }
//   }
// whose constructor stores the object it constructs where any code can get it
// back.
DexClass* create_publishing_base() {
  auto* base_type = DexType::make_type("LExtBase;");
  ClassCreator base_cc(base_type);
  base_cc.set_super(type::java_lang_Object());
  base_cc.set_external();
  auto* last_ref = DexField::make_field("LExtBase;.last:LExtBase;");
  auto* last = dynamic_cast<DexField*>(last_ref);
  last->set_access(ACC_PUBLIC | ACC_STATIC | ACC_VOLATILE);
  last->set_external();
  base_cc.add_field(last);
  add_external_method(&base_cc, "LExtBase;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  return base_cc.create();
}

// Adds to Foo
//   static int read() { return ((Foo) ExtBase.last).count; }
// which reads the object that ExtBase's constructor stored.
DexMethod* add_published_count_reader(ClassCreator* cc) {
  auto* read = assembler::method_from_string(R"(
    (method (public static) "LFoo;.read:()I"
      ((sget-object "LExtBase;.last:LExtBase;")
       (move-result-pseudo-object v0)
       (check-cast v0 "LFoo;")
       (move-result-pseudo-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v0)
       (return v0)))
  )");
  cc->add_method(read);
  return read;
}

TEST_F(FinalInlineTest, callAfterPublishingExternalConstructorBlocksInference) {
  // final class Foo extends ExtBase {
  //   static int seen;
  //   final int count;
  //   Foo() { super(); seen = read(); count = 7; }
  //   static int read() { return ((Foo) ExtBase.last).count; }
  // }
  // ExtBase() stores the object in ExtBase.last without calling any app code,
  // and read(), which takes no argument, then reads count from there before
  // it is set: seen must be 0.
  auto* base = create_publishing_base();
  m_cc->set_super(base->get_type());
  add_count_field();
  auto* seen_ref = DexField::make_field("LFoo;.seen:I");
  auto* seen_field = seen_ref->make_concrete(ACC_STATIC);
  m_cc->add_field(seen_field);
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (invoke-static () "LFoo;.read:()I")
       (move-result v1)
       (sput v1 "LFoo;.seen:I")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* read = add_published_count_reader(m_cc.get());
  auto* cls = m_cc->create();
  auto original = assembler::to_s_expr(read->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest,
       callAfterPublishingExternalConstructorInAppSuperclassBlocksInference) {
  // class Base extends ExtBase {
  //   Base() { super(); new Poller().poll(); }
  // }
  // class Poller { void poll() { Foo.seen = Foo.read(); } }
  // final class Foo extends Base {
  //   static int seen;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   static int read() { return ((Foo) ExtBase.last).count; }
  // }
  // Poller.poll() runs inside Foo's call of Base(), after ExtBase() stored the
  // object, and reads count before it is set. The call of poll() is not given
  // the object, and Poller is unrelated to Foo: only ExtBase(), which lets the
  // object escape, blocks the fold.
  auto* ext_base = create_publishing_base();
  auto* poller_type = DexType::make_type("LPoller;");
  ClassCreator poller_cc(poller_type);
  poller_cc.set_super(type::java_lang_Object());
  auto* poller_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LPoller;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (return-void)))
  )");
  poller_cc.add_method(poller_ctor);
  auto* poller_poll = assembler::method_from_string(R"(
    (method (public) "LPoller;.poll:()V"
      ((load-param-object v0)
       (invoke-static () "LFoo;.read:()I")
       (move-result v1)
       (sput v1 "LFoo;.seen:I")
       (return-void)))
  )");
  poller_cc.add_method(poller_poll);
  auto* poller = poller_cc.create();
  auto* base_type = DexType::make_type("LBase;");
  ClassCreator base_cc(base_type);
  base_cc.set_super(ext_base->get_type());
  auto* base_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (new-instance "LPoller;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1) "LPoller;.<init>:()V")
       (invoke-virtual (v1) "LPoller;.poll:()V")
       (return-void)))
  )");
  base_cc.add_method(base_ctor);
  auto* base = base_cc.create();

  m_cc->set_super(base->get_type());
  add_count_field();
  auto* seen_ref = DexField::make_field("LFoo;.seen:I");
  auto* seen_field = seen_ref->make_concrete(ACC_STATIC);
  m_cc->add_field(seen_field);
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* read = add_published_count_reader(m_cc.get());
  auto* cls = m_cc->create();
  auto original = assembler::to_s_expr(read->get_code());

  run({cls, base, poller}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, throwAfterPublishingConstructorBlocksInference) {
  // class AppBase extends ExtBase {
  //   AppBase(IOException e) throws IOException {
  //     super();
  //     if (e != null) throw e;
  //   }
  // }
  // final class Foo extends AppBase {
  //   final int count;
  //   Foo(IOException e) throws IOException { super(e); count = 7; }
  //   static int read() { return ((Foo) ExtBase.last).count; }
  // }
  // When AppBase() throws, the caller that catches the exception may call
  // read(), which reads count from the object that ExtBase() stored: 0. No
  // call runs after ExtBase(), but the throw hands control to that caller
  // before count is set.
  auto* ext_base = create_publishing_base();
  auto* app_base_type = DexType::make_type("LAppBase;");
  ClassCreator base_cc(app_base_type);
  base_cc.set_super(ext_base->get_type());
  auto* base_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LAppBase;.<init>:(Ljava/io/IOException;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (if-eqz v1 :done)
       (throw v1)
       (:done)
       (return-void)))
  )");
  base_cc.add_method(base_ctor);
  auto* base = base_cc.create();

  m_cc->set_super(base->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/io/IOException;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0 v1) "LAppBase;.<init>:(Ljava/io/IOException;)V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* read = add_published_count_reader(m_cc.get());
  auto* cls = m_cc->create();
  auto original = assembler::to_s_expr(read->get_code());

  run({cls, base}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, volatileReadAfterPublishingConstructorBlocksInference) {
  // class Gate { volatile boolean ready; }
  // final class Foo extends ExtBase {
  //   final int count;
  //   Foo(Gate gate) { super(); while (!gate.ready) {} count = 7; }
  //   static int read() { return ((Foo) ExtBase.last).count; }
  // }
  // Another thread may call read() and then set gate.ready. The constructor
  // stores 7 only after it reads true from gate.ready. That volatile write
  // and read order the other thread's read of count before the store, with
  // no data race, so the read must see 0.
  auto* base = create_publishing_base();
  auto* gate_type = DexType::make_type("LGate;");
  ClassCreator gate_cc(gate_type);
  gate_cc.set_super(type::java_lang_Object());
  auto* ready_ref = DexField::make_field("LGate;.ready:Z");
  auto* ready_field = ready_ref->make_concrete(ACC_PUBLIC | ACC_VOLATILE);
  gate_cc.add_field(ready_field);
  auto* gate = gate_cc.create();

  m_cc->set_super(base->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LGate;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (:loop)
       (iget-boolean v1 "LGate;.ready:Z")
       (move-result-pseudo v2)
       (if-eqz v2 :loop)
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* read = add_published_count_reader(m_cc.get());
  auto* cls = m_cc->create();
  auto original = assembler::to_s_expr(read->get_code());

  run({cls, gate}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, monitorAfterPublishingConstructorBlocksInference) {
  // final class Foo extends ExtBase {
  //   final int count;
  //   Foo(Object lock) { super(); synchronized (lock) {} count = 7; }
  //   static int read() { return ((Foo) ExtBase.last).count; }
  // }
  // Another thread that holds the lock may call read() before it releases
  // the lock: its read of count happens before the store of 7 and must see 0.
  auto* base = create_publishing_base();
  m_cc->set_super(base->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (monitor-enter v1)
       (monitor-exit v1)
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* read = add_published_count_reader(m_cc.get());
  auto* cls = m_cc->create();
  auto original = assembler::to_s_expr(read->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest,
       staticFieldReadAfterPublishingConstructorBlocksInference) {
  // class Holder { static final int LIMIT = compute(); ... }
  // final class Foo extends ExtBase {
  //   final int count;
  //   Foo() { super(); int limit = Holder.LIMIT; count = 7; }
  //   static int read() { return ((Foo) ExtBase.last).count; }
  // }
  // Reading Holder.LIMIT may run Holder's static initializer, which may call
  // read() while count is still 0.
  auto* base = create_publishing_base();
  m_cc->set_super(base->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (sget "LHolder;.LIMIT:I")
       (move-result-pseudo v1)
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* read = add_published_count_reader(m_cc.get());
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(read->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest,
       externalConstructorInterfaceArgumentNotImplementedBlocksInference) {
  // External classes:
  //   public interface Marker {}
  //   public interface Callback { void read(ExtHolder h); }
  //   public class ExtHolder {
  //     public ExtHolder(Marker m) { ((Callback) (Object) m).read(this); }
  //   }
  // App classes, Foo compiled against a version of Reader that also
  // implemented Marker:
  //   class Reader implements Callback {
  //     static int seen;
  //     public void read(ExtHolder h) { seen = ((Foo) h).count; }
  //   }
  //   final class Foo extends ExtHolder {
  //     final int count;
  //     Foo(Reader r) { super(r); count = 7; }
  //   }
  // The verifier accepts the Reader where a Marker is expected, so
  // ExtHolder() may call Reader.read(), which reads count while it is 0, even
  // though no class of the app implements Marker.
  auto* marker_type = DexType::make_type("LMarker;");
  ClassCreator marker_cc(marker_type);
  marker_cc.set_super(type::java_lang_Object());
  marker_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  marker_cc.set_external();
  marker_cc.create();
  auto* callback_type = DexType::make_type("LCallback;");
  ClassCreator callback_cc(callback_type);
  callback_cc.set_super(type::java_lang_Object());
  callback_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  callback_cc.set_external();
  add_external_method(&callback_cc, "LCallback;.read:(LExtHolder;)V",
                      ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
  callback_cc.create();
  auto* holder_type = DexType::make_type("LExtHolder;");
  ClassCreator holder_cc(holder_type);
  holder_cc.set_super(type::java_lang_Object());
  holder_cc.set_external();
  add_external_method(&holder_cc, "LExtHolder;.<init>:(LMarker;)V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  auto* holder = holder_cc.create();

  auto* reader_type = DexType::make_type("LReader;");
  ClassCreator reader_cc(reader_type);
  reader_cc.set_super(type::java_lang_Object());
  reader_cc.add_interface(callback_type);
  create_field_with_zero_value("LReader;.seen:I", &reader_cc);
  auto* reader_read = assembler::method_from_string(R"(
    (method (public) "LReader;.read:(LExtHolder;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (check-cast v1 "LFoo;")
       (move-result-pseudo-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v2)
       (sput v2 "LReader;.seen:I")
       (return-void)))
  )");
  reader_cc.add_method(reader_read);
  auto* reader = reader_cc.create();

  m_cc->set_super(holder->get_type());
  m_cc->set_access(ACC_PUBLIC | ACC_FINAL);
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LReader;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0 v1) "LExtHolder;.<init>:(LMarker;)V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader_read->get_code());

  run({reader, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader_read->get_code()), original);
}

TEST_F(FinalInlineTest, missingSuperclassDefinitionBlocksInference) {
  // class Foo extends MissingBase {  // MissingBase has no definition; its
  //   static int observed;           // constructor may call hook()
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public void hook() { observed = count; }  // count is 0
  // }
  auto* missing_base_type = DexType::make_type("LMissingBase;");
  m_cc->set_super(missing_base_type);
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LMissingBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LFoo;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(hook);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(hook->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(hook->get_code()), original);
}

TEST_F(FinalInlineTest,
       externalConstructorBelowMissingSuperclassBlocksInference) {
  // class Foo extends HashMap {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); describe(this); count = 7; }
  //   static void describe(Object o) { o.toString(); }
  //   public String toString() { observed = count; return null; }
  // }
  // HashMap's superclass AbstractMap is missing from the input, so the class
  // definitions do not show that a Foo is an Object. The check then counts
  // Object and every class or interface that is not part of the app as a
  // possible supertype of Foo. So describe()'s call of Object.toString()
  // counts as a possible call on the object; at run time it can run
  // Foo.toString() while count is still 0. The call of HashMap() also blocks
  // the fold: Redex has no body for it and cannot rule out a callback.
  auto* hash_map_type = DexType::make_type("Ljava/util/HashMap;");
  ClassCreator hash_map_cc(hash_map_type);
  auto* abstract_map_type = DexType::make_type("Ljava/util/AbstractMap;");
  hash_map_cc.set_super(abstract_map_type);
  hash_map_cc.set_external();
  add_external_method(&hash_map_cc, "Ljava/util/HashMap;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  auto* hash_map = hash_map_cc.create();

  m_cc->set_super(hash_map->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/util/HashMap;.<init>:()V")
       (invoke-static (v0) "LFoo;.describe:(Ljava/lang/Object;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_describe = assembler::method_from_string(R"(
    (method (public static) "LFoo;.describe:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (invoke-virtual (v0) "Ljava/lang/Object;.toString:()Ljava/lang/String;")
       (return-void)))
  )");
  m_cc->add_method(foo_describe);
  auto* to_string = assembler::method_from_string(R"(
    (method (public) "LFoo;.toString:()Ljava/lang/String;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (const v1 0)
       (return-object v1)))
  )");
  m_cc->add_method(to_string);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(to_string->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(to_string->get_code()), original);
}

TEST_F(FinalInlineTest,
       allowlistedAppConstructorBelowMissingSuperclassBlocksInference) {
  // class Bar extends Missing { Bar() { super(); } }
  // class Foo extends Bar {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); describe(this); count = 7; }
  //   static void describe(Object o) { o.toString(); }
  //   public String toString() { observed = count; return null; }
  // }
  // Like externalConstructorBelowMissingSuperclassBlocksInference, but the
  // superclass missing from the input is above an app class, and the config
  // allowlists `<init>`. The check counts Object as a possible supertype of
  // Foo, so it follows describe()'s call of Object.toString(), which runs
  // Foo.toString() while count is still 0. The allowlist covers only the
  // field reads in Bar()'s own code, so the call of Missing's constructor in
  // Bar() also blocks the fold.
  auto* missing_type = DexType::make_type("LMissing;");
  ClassCreator bar_cc(DexType::make_type("LBar;"));
  bar_cc.set_super(missing_type);
  bar_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBar;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LMissing;.<init>:()V")
       (return-void)))
  )"));
  auto* bar = bar_cc.create();

  m_cc->set_super(bar->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LBar;.<init>:()V")
       (invoke-static (v0) "LFoo;.describe:(Ljava/lang/Object;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.describe:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (invoke-virtual (v0) "Ljava/lang/Object;.toString:()Ljava/lang/String;")
       (return-void)))
  )"));
  auto* to_string = assembler::method_from_string(R"(
    (method (public) "LFoo;.toString:()Ljava/lang/String;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (const v1 0)
       (return-object v1)))
  )");
  m_cc->add_method(to_string);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(to_string->get_code());

  run({bar, cls}, /* xstores */ nullptr, /* create_init_class_insns */ false,
      {"<init>"});

  EXPECT_EQ(assembler::to_s_expr(to_string->get_code()), original);
}

TEST_F(FinalInlineTest, externalCallbackFromConstructorBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { observed = ExtHelper.runNow(this, new Reader()); count = 7; }
  // }
  // class Reader implements ExtCallback {
  //   public int read(Object value) { return ((Foo) value).count; }  // 0
  // }
  // ExtCallback and ExtHelper are external classes; runNow(value, callback)
  // returns callback.read(value).
  auto [reader, read] = create_external_callback_classes();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (new-instance "LReader;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1) "LReader;.<init>:()V")
       (invoke-static (v0 v1) "LExtHelper;.runNow:(Ljava/lang/Object;LExtCallback;)I")
       (move-result v2)
       (sput v2 "LFoo;.observed:I")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(read->get_code());

  run({cls, reader}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest,
       externalCallReceivingObjectAsMissingInterfaceBlocksInference) {
  // class Foo implements MissingRunnable {  // MissingRunnable has no
  //   static int observed;                  // definition
  //   final int count;
  //   Foo() { ExtHelper.start(this); count = 7; }
  //   public void run() { observed = count; }  // 0
  // }
  // ExtHelper is an external class; start(ExtRunnable runnable) may call
  // runnable.run(). ExtRunnable is not a type the object is known to have,
  // but the constructor passes the object to start().
  auto* helper_type = DexType::make_type("LExtHelper;");
  ClassCreator helper_cc(helper_type);
  helper_cc.set_super(type::java_lang_Object());
  helper_cc.set_external();
  add_external_method(&helper_cc, "LExtHelper;.start:(LExtRunnable;)V",
                      ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);
  helper_cc.create();

  auto* missing_runnable_type = DexType::make_type("LMissingRunnable;");
  m_cc->add_interface(missing_runnable_type);
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LExtHelper;.start:(LExtRunnable;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* run_method = assembler::method_from_string(R"(
    (method (public) "LFoo;.run:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(run_method);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(run_method->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(run_method->get_code()), original);
}

TEST_F(FinalInlineTest, nativeMethodReceivingObjectBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { nativeSetup(); count = 7; }
  //   private native void nativeSetup();  // JNI may read count: 0
  // }
  add_count_field();
  auto* native_setup_ref = DexMethod::make_method("LFoo;.nativeSetup:()V");
  auto* native_setup_method = native_setup_ref->make_concrete(
      ACC_PRIVATE | ACC_NATIVE, /* is_virtual */ false);
  m_cc->add_method(native_setup_method);
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-direct (v0) "LFoo;.nativeSetup:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, allowlistedExternalCallBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { ExtInjector.injectMe(this); count = 7; }
  // }
  // ExtInjector is an external class: Redex has the declaration of injectMe
  // but not its code, which may read count before Foo() sets it. The config
  // allowlists injectMe, but that exempts only the field reads in a method's
  // code, so no field of Foo is eligible.
  auto* injector_type = DexType::make_type("LExtInjector;");
  ClassCreator injector_cc(injector_type);
  injector_cc.set_super(type::java_lang_Object());
  injector_cc.set_external();
  add_external_method(&injector_cc,
                      "LExtInjector;.injectMe:(Ljava/lang/Object;)V",
                      ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);
  injector_cc.create();

  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LExtInjector;.injectMe:(Ljava/lang/Object;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({cls}, /* xstores */ nullptr, /* create_init_class_insns */ false,
      {"injectMe"});

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest,
       allowlistedAppConstructorReachingExternalConstructorBlocksInference) {
  // class AppBase extends ExtBase { AppBase() { super(); } }
  // class Foo extends AppBase {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public void hook() { observed = count; }
  // }
  // Like externalConstructorReachedThroughAppSuperclassBlocksInference, but
  // the config allowlists `<init>`. That exempts AppBase()'s own field reads
  // only: its call of ExtBase(), which may call hook() while count is still 0,
  // is still checked.
  auto* ext = create_external_base();
  auto* app_base_type = DexType::make_type("LAppBase;");
  ClassCreator app_base_cc(app_base_type);
  app_base_cc.set_super(ext->get_type());
  auto* app_base_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LAppBase;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (return-void)))
  )");
  app_base_cc.add_method(app_base_ctor);
  auto* app_base = app_base_cc.create();

  m_cc->set_super(app_base->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LAppBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LFoo;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(hook);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(hook->get_code());

  run({app_base, cls}, /* xstores */ nullptr,
      /* create_init_class_insns */ false, {"<init>"});

  EXPECT_EQ(assembler::to_s_expr(hook->get_code()), original);
}

TEST_F(FinalInlineTest, unresolvedAllowlistedCallBlocksInference) {
  // Like allowlistedExternalCallBlocksInference, but MissingInjector has no
  // definition, so the call does not resolve, and a call that does not
  // resolve makes the check give up whatever its name.
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LMissingInjector;.injectMe:(Ljava/lang/Object;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({cls}, /* xstores */ nullptr, /* create_init_class_insns */ false,
      {"injectMe"});

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, allowlistedExternalConstructorBlocksInference) {
  // class Foo extends Exception {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public Throwable fillInStackTrace() { observed = count; return this; }
  // }
  // Like fillInStackTraceOverrideBlocksInference, but the config allowlists
  // `<init>`. Exception() still lets the object escape: the config does not
  // exempt a constructor Redex has no code for.
  auto* exception = create_exception_classes();
  m_cc->set_super(exception->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Exception;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* fill = assembler::method_from_string(R"(
    (method (public) "LFoo;.fillInStackTrace:()Ljava/lang/Throwable;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-object v0)))
  )");
  m_cc->add_method(fill);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(fill->get_code());

  run({cls}, /* xstores */ nullptr, /* create_init_class_insns */ false,
      {"<init>"});

  EXPECT_EQ(assembler::to_s_expr(fill->get_code()), original);
}

TEST_F(FinalInlineTest, externalCallbackFromCalledMethodBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { init(this); count = 7; }
  //   static void init(Foo foo) {
  //     observed = ExtHelper.runNow(foo, new Reader());
  //   }
  // }
  // class Reader implements ExtCallback {
  //   public int read(Object value) { return ((Foo) value).count; }  // 0
  // }
  // Like externalCallbackFromConstructorBlocksInference, but the external call
  // is in a method that the constructor calls, where its Object parameter
  // may hold the object.
  auto [reader, read] = create_external_callback_classes();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.init:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_init = assembler::method_from_string(R"(
    (method (public static) "LFoo;.init:(LFoo;)V"
      ((load-param-object v0)
       (new-instance "LReader;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1) "LReader;.<init>:()V")
       (invoke-static (v0 v1) "LExtHelper;.runNow:(Ljava/lang/Object;LExtCallback;)I")
       (move-result v2)
       (sput v2 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(foo_init);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(read->get_code());

  run({cls, reader}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, externalCallWithoutObjectInCalleeAllowsInference) {
  // class Foo {
  //   final int count;
  //   Foo() { init(this); count = 7; }
  //   static void init(Foo foo) { ExtLog.v("init"); }
  // }
  // ExtLog is an external class. v(String) cannot receive the object, so every
  // read of count sees 7.
  create_string_class();
  auto* log_type = DexType::make_type("LExtLog;");
  ClassCreator log_cc(log_type);
  log_cc.set_super(type::java_lang_Object());
  log_cc.set_external();
  add_external_method(&log_cc, "LExtLog;.v:(Ljava/lang/String;)V",
                      ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);
  log_cc.create();

  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.init:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_init = assembler::method_from_string(R"(
    (method (public static) "LFoo;.init:(LFoo;)V"
      ((load-param-object v0)
       (const-string "init")
       (move-result-pseudo-object v1)
       (invoke-static (v1) "LExtLog;.v:(Ljava/lang/String;)V")
       (return-void)))
  )");
  m_cc->add_method(foo_init);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, savedObjectReadThroughInheritedMethodBlocksInference) {
  // class Base {
  //   static Foo saved;
  //   static int observed;
  //   void describe() { observed = saved.count; }  // runs inside Foo(): 0
  // }
  // class Other extends Base {}
  // class Foo extends Base {
  //   final int count;
  //   Foo(Other other) { helper(this, other); count = 7; }
  //   static void helper(Foo foo, Other other) {
  //     Base.saved = foo;
  //     other.describe();
  //   }
  // }
  // other.describe() cannot run on the object, but it resolves to the
  // inherited Base.describe(), which reads the object through Base.saved.
  auto* base_type = DexType::make_type("LBase;");
  ClassCreator base_cc(base_type);
  base_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBase;.saved:LFoo;", &base_cc);
  create_field_with_zero_value("LBase;.observed:I", &base_cc);
  auto* base_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (return-void)))
  )");
  base_cc.add_method(base_ctor);
  auto* describe = assembler::method_from_string(R"(
    (method (public) "LBase;.describe:()V"
      ((load-param-object v0)
       (sget-object "LBase;.saved:LFoo;")
       (move-result-pseudo-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LBase;.observed:I")
       (return-void)))
  )");
  base_cc.add_method(describe);
  auto* base = base_cc.create();
  auto* other_type = DexType::make_type("LOther;");
  ClassCreator other_cc(other_type);
  other_cc.set_super(base->get_type());
  auto* other = other_cc.create();
  m_cc->set_super(base->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LOther;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "LBase;.<init>:()V")
       (invoke-static (v0 v1) "LFoo;.helper:(LFoo;LOther;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_helper = assembler::method_from_string(R"(
    (method (public static) "LFoo;.helper:(LFoo;LOther;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (sput-object v0 "LBase;.saved:LFoo;")
       (invoke-virtual (v1) "LOther;.describe:()V")
       (return-void)))
  )");
  m_cc->add_method(foo_helper);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(describe->get_code());

  run({base, other, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(describe->get_code()), original);
}

TEST_F(FinalInlineTest, overrideInOtherClassReceivingObjectBlocksInference) {
  // class Helper { void take(Foo foo) {} }
  // class Helper2 extends Helper {
  //   void take(Foo foo) { Foo.observed = foo.count; }  // runs inside Foo(): 0
  // }
  // class Foo {
  //   static int observed;
  //   final int count;
  //   Foo() { Helper h = new Helper2(); h.take(this); count = 7; }
  // }
  // h.take(this) runs Helper2.take() on h. Helper2 is not one of the types
  // the Foo may have; the Foo arrives as the argument.
  ClassCreator helper_cc(DexType::make_type("LHelper;"));
  helper_cc.set_super(type::java_lang_Object());
  helper_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LHelper;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (return-void)))
  )"));
  helper_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LHelper;.take:(LFoo;)V"
      ((load-param-object v0) (load-param-object v1) (return-void)))
  )"));
  auto* helper = helper_cc.create();
  ClassCreator helper2_cc(DexType::make_type("LHelper2;"));
  helper2_cc.set_super(helper->get_type());
  helper2_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LHelper2;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LHelper;.<init>:()V")
       (return-void)))
  )"));
  auto* take = assembler::method_from_string(R"(
    (method (public) "LHelper2;.take:(LFoo;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v2)
       (sput v2 "LFoo;.observed:I")
       (return-void)))
  )");
  helper2_cc.add_method(take);
  auto* helper2 = helper2_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (new-instance "LHelper2;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1) "LHelper2;.<init>:()V")
       (invoke-virtual (v1 v0) "LHelper;.take:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(take->get_code());

  run({helper, helper2, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(take->get_code()), original);
}

TEST_F(FinalInlineTest, overrideOnParameterReceivingObjectBlocksInference) {
  // class Worker { void observe(Object o) {} }
  // class ReadingWorker extends Worker {
  //   void observe(Object o) { Foo.observed = ((Foo) o).count; }
  // }
  // class Foo {
  //   static int observed;
  //   final int count;
  //   Foo(Worker w) { w.observe(this); count = 7; }
  // }
  // `new Foo(new ReadingWorker())` observes the Foo while its count is still
  // 0. The receiver w is a parameter, so any override of Worker.observe() may
  // run.
  ClassCreator worker_cc(DexType::make_type("LWorker;"));
  worker_cc.set_super(type::java_lang_Object());
  worker_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LWorker;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (return-void)))
  )"));
  worker_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LWorker;.observe:(Ljava/lang/Object;)V"
      ((load-param-object v0) (load-param-object v1) (return-void)))
  )"));
  auto* worker = worker_cc.create();
  ClassCreator reading_cc(DexType::make_type("LReadingWorker;"));
  reading_cc.set_super(worker->get_type());
  reading_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LReadingWorker;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LWorker;.<init>:()V")
       (return-void)))
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public) "LReadingWorker;.observe:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (check-cast v1 "LFoo;")
       (move-result-pseudo-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v2)
       (sput v2 "LFoo;.observed:I")
       (return-void)))
  )");
  reading_cc.add_method(observe);
  auto* reading = reading_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LWorker;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-virtual (v1 v0) "LWorker;.observe:(Ljava/lang/Object;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({worker, reading, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       calleeWithoutObjectParameterExcludedFromOptimizationBlocksInference) {
  // class Foo {
  //   static Foo saved;
  //   static int observed;
  //   final int count;
  //   Foo() { save(this); count = 7; }
  //   static void save(Foo foo) { saved = foo; peek(); }
  //   static void peek() { observed = saved.count; }  // 0
  // }
  // peek() is excluded from optimization, so the code that runs may differ
  // from the body Redex sees. It takes no parameter that can hold the
  // object, but it may still read the object through saved.
  add_count_field();
  create_field_with_zero_value("LFoo;.saved:LFoo;", m_cc.get());
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.save:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_save = assembler::method_from_string(R"(
    (method (public static) "LFoo;.save:(LFoo;)V"
      ((load-param-object v0)
       (sput-object v0 "LFoo;.saved:LFoo;")
       (invoke-static () "LFoo;.peek:()V")
       (return-void)))
  )");
  m_cc->add_method(foo_save);
  auto* peek = assembler::method_from_string(R"(
    (method (public static) "LFoo;.peek:()V"
      ((sget-object "LFoo;.saved:LFoo;")
       (move-result-pseudo-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v0)
       (sput v0 "LFoo;.observed:I")
       (return-void)))
  )");
  peek->rstate.set_no_optimizations();
  m_cc->add_method(peek);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, fillInStackTraceOverrideBlocksInference) {
  // class Foo extends Exception {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public Throwable fillInStackTrace() { observed = count; return this; }
  // }
  // Throwable's constructor calls fillInStackTrace(), where count is still 0.
  auto* exception = create_exception_classes();
  m_cc->set_super(exception->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Exception;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* fill = assembler::method_from_string(R"(
    (method (public) "LFoo;.fillInStackTrace:()Ljava/lang/Throwable;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-object v0)))
  )");
  m_cc->add_method(fill);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(fill->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(fill->get_code()), original);
}

TEST_F(FinalInlineTest, subclassOverrideOfExternalMethodBlocksInference) {
  // class Foo extends Exception {
  //   final int count;
  //   Foo() { super(); count = 7; }
  // }
  // class Sub extends Foo {
  //   static int observed;
  //   public Throwable fillInStackTrace() { observed = count; return this; }
  // }
  // Building a Sub runs Foo(), whose superclass constructor calls
  // Sub.fillInStackTrace(), where count is still 0.
  auto* exception = create_exception_classes();
  m_cc->set_super(exception->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Exception;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* cls = m_cc->create();
  auto* sub_type = DexType::make_type("LSub;");
  ClassCreator sub_cc(sub_type);
  sub_cc.set_super(cls->get_type());
  create_field_with_zero_value("LSub;.observed:I", &sub_cc);
  auto* sub_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LSub;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LFoo;.<init>:()V")
       (return-void)))
  )");
  sub_cc.add_method(sub_ctor);
  auto* fill = assembler::method_from_string(R"(
    (method (public) "LSub;.fillInStackTrace:()Ljava/lang/Throwable;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LSub;.observed:I")
       (return-object v0)))
  )");
  sub_cc.add_method(fill);
  auto* sub = sub_cc.create();
  const auto original = assembler::to_s_expr(fill->get_code());

  run({cls, sub}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(fill->get_code()), original);
}

TEST_F(FinalInlineTest, implementedAbstractExternalMethodBlocksInference) {
  // class Foo extends ExtList {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public int size() { observed = count; return 0; }
  // }
  // ExtList is an external class with an abstract size(), which its constructor
  // may call, like AbstractList's subclasses that call size(); count is
  // still 0 there.
  auto* list_type = DexType::make_type("LExtList;");
  ClassCreator list_cc(list_type);
  list_cc.set_super(type::java_lang_Object());
  list_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  list_cc.set_external();
  add_external_method(&list_cc, "LExtList;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  add_external_method(&list_cc, "LExtList;.size:()I", ACC_PUBLIC | ACC_ABSTRACT,
                      /* is_virtual */ true);
  auto* list = list_cc.create();

  m_cc->set_super(list->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtList;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* size = assembler::method_from_string(R"(
    (method (public) "LFoo;.size:()I"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (const v1 0)
       (return v1)))
  )");
  m_cc->add_method(size);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(size->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(size->get_code()), original);
}

TEST_F(FinalInlineTest,
       interfaceMethodImplementedThroughExternalSuperclassBlocksInference) {
  // interface ExtListener { void onEvent(); }
  // abstract class ExtWidget implements ExtListener { ExtWidget() {...} }
  // class Foo extends ExtWidget {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public void onEvent() { observed = count; }
  // }
  // ExtListener and ExtWidget are external types. ExtWidget's constructor may
  // register the object as a listener that other code notifies at once; count
  // is still 0 then. Foo itself names no external interface.
  auto* listener_type = DexType::make_type("LExtListener;");
  ClassCreator listener_cc(listener_type);
  listener_cc.set_super(type::java_lang_Object());
  listener_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  listener_cc.set_external();
  add_external_method(&listener_cc, "LExtListener;.onEvent:()V",
                      ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
  auto* listener = listener_cc.create();

  auto* widget_type = DexType::make_type("LExtWidget;");
  ClassCreator widget_cc(widget_type);
  widget_cc.set_super(type::java_lang_Object());
  widget_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  widget_cc.add_interface(listener->get_type());
  widget_cc.set_external();
  add_external_method(&widget_cc, "LExtWidget;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  auto* widget = widget_cc.create();

  m_cc->set_super(widget->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtWidget;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* on_event = assembler::method_from_string(R"(
    (method (public) "LFoo;.onEvent:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(on_event);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(on_event->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(on_event->get_code()), original);
}

TEST_F(FinalInlineTest,
       missingInterfaceOfSubclassOfExternalClassBlocksInference) {
  // class Foo extends ExtBase implements MissingListener {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public void onEvent() { observed = count; }
  // }
  // MissingListener is an interface missing from the input. ExtBase's
  // constructor may call onEvent() through it, where count is still 0, and the
  // method override graph cannot link Foo.onEvent() to it.
  auto* ext = create_external_base();
  m_cc->set_super(ext->get_type());
  auto* missing_listener_type = DexType::make_type("LMissingListener;");
  m_cc->add_interface(missing_listener_type);
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* on_event = assembler::method_from_string(R"(
    (method (public) "LFoo;.onEvent:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(on_event);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(on_event->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(on_event->get_code()), original);
}

TEST_F(FinalInlineTest,
       externalConstructorReceivingObjectAsArgumentBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { new ExtRunner(this, new Reader()); count = 7; }
  // }
  // class Reader implements ExtCallback {
  //   public int read(Object value) { return ((Foo) value).count; }  // 0
  // }
  // ExtRunner is an external class whose constructor
  // `ExtRunner(Object value, ExtCallback callback)` calls
  // callback.read(value). Foo overrides no external method, but the object
  // reaches ExtRunner's constructor as an argument, not as its receiver, so
  // that constructor can hand it to app code of another class.
  auto [reader, read] = create_external_callback_classes();
  auto* runner_type = DexType::make_type("LExtRunner;");
  ClassCreator runner_cc(runner_type);
  runner_cc.set_super(type::java_lang_Object());
  runner_cc.set_external();
  add_external_method(&runner_cc,
                      "LExtRunner;.<init>:(Ljava/lang/Object;LExtCallback;)V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  runner_cc.create();

  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (new-instance "LReader;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1) "LReader;.<init>:()V")
       (new-instance "LExtRunner;")
       (move-result-pseudo-object v2)
       (invoke-direct (v2 v0 v1) "LExtRunner;.<init>:(Ljava/lang/Object;LExtCallback;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(read->get_code());

  run({cls, reader}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, externalConstructorStoringObjectBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() {
  //     ExtBox box = new ExtBox(this);
  //     ((Foo) box.get()).observe();
  //     count = 7;
  //   }
  //   void observe() { observed = count; }  // 0
  // }
  // ExtBox is an external class like AtomicReference: its constructor
  // `ExtBox(Object value)` stores value, and get() returns it. No class gives
  // the constructor app code to run, but the object reaches it as an argument,
  // not as its receiver, and the box hands the object back to Foo.observe().
  auto* box_type = DexType::make_type("LExtBox;");
  ClassCreator box_cc(box_type);
  box_cc.set_super(type::java_lang_Object());
  box_cc.set_external();
  add_external_method(&box_cc, "LExtBox;.<init>:(Ljava/lang/Object;)V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  add_external_method(&box_cc, "LExtBox;.get:()Ljava/lang/Object;", ACC_PUBLIC,
                      /* is_virtual */ true);
  box_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (new-instance "LExtBox;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1 v0) "LExtBox;.<init>:(Ljava/lang/Object;)V")
       (invoke-virtual (v1) "LExtBox;.get:()Ljava/lang/Object;")
       (move-result-object v2)
       (check-cast v2 "LFoo;")
       (move-result-pseudo-object v2)
       (invoke-virtual (v2) "LFoo;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* observe = assembler::method_from_string(R"(
    (method (public) "LFoo;.observe:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(observe);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       externalConstructorArgumentOverridingExternalMethodBlocksInference) {
  // class Foo extends ExtTask {
  //   final int count;
  //   Foo() { super(new Reader()); count = 7; }
  // }
  // class Reader extends ExtReader {
  //   public int read(Object value) { return ((Foo) value).count; }  // 0
  // }
  // ExtReader and ExtTask are external classes: ExtReader declares an abstract
  // `int read(Object value)`, and ExtTask's constructor `ExtTask(ExtReader
  // reader)` calls reader.read(this). Foo overrides no external method, but
  // the argument may be a Reader, whose read() implements an external method,
  // so ExtTask's constructor can run app code that reads count before it is
  // set.
  auto classes = create_reader_classes("LExtTask;.<init>:(LExtReader;)V");

  m_cc->set_super(classes.task->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (new-instance "LReader;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1) "LReader;.<init>:()V")
       (invoke-direct (v0 v1) "LExtTask;.<init>:(LExtReader;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(classes.read->get_code());

  run({cls, classes.reader}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(classes.read->get_code()), original);
}

TEST_F(FinalInlineTest,
       arrayArgumentElementOverridingExternalMethodBlocksInference) {
  // class Foo extends ExtTask {
  //   final int count;
  //   Foo() { super(new ExtReader[] {new Reader()}); count = 7; }
  // }
  // Like externalConstructorArgumentOverridingExternalMethodBlocksInference,
  // but ExtTask's constructor `ExtTask(ExtReader[] readers)` calls read(this)
  // on each element. Code of external classes can reach the elements of an
  // array it is given, so the array may give it a Reader, whose read()
  // implements an external method and reads count before it is set.
  auto classes = create_reader_classes("LExtTask;.<init>:([LExtReader;)V");

  m_cc->set_super(classes.task->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (new-instance "LReader;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1) "LReader;.<init>:()V")
       (const v2 1)
       (new-array v2 "[LExtReader;")
       (move-result-pseudo-object v3)
       (const v2 0)
       (aput-object v1 v3 v2)
       (invoke-direct (v0 v3) "LExtTask;.<init>:([LExtReader;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(classes.read->get_code());

  run({cls, classes.reader}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(classes.read->get_code()), original);
}

TEST_F(FinalInlineTest, arrayPassedAsSerializableArgumentBlocksInference) {
  // class Foo extends ExtTask {
  //   final int count;
  //   Foo() { super(new ExtReader[] {new Reader()}); count = 7; }
  // }
  // Like arrayArgumentElementOverridingExternalMethodBlocksInference, but the
  // constructor is `ExtTask(Serializable value)`. An array is a Serializable,
  // so a Serializable argument may be an array, whose elements may be
  // instances of any class, a Reader among them.
  auto* serializable_type = DexType::make_type("Ljava/io/Serializable;");
  ClassCreator serializable_cc(serializable_type);
  serializable_cc.set_super(type::java_lang_Object());
  serializable_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  serializable_cc.set_external();
  serializable_cc.create();
  auto classes =
      create_reader_classes("LExtTask;.<init>:(Ljava/io/Serializable;)V");

  m_cc->set_super(classes.task->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (new-instance "LReader;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1) "LReader;.<init>:()V")
       (const v2 1)
       (new-array v2 "[LExtReader;")
       (move-result-pseudo-object v3)
       (const v2 0)
       (aput-object v1 v3 v2)
       (invoke-direct (v0 v3) "LExtTask;.<init>:(Ljava/io/Serializable;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(classes.read->get_code());

  run({cls, classes.reader}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(classes.read->get_code()), original);
}

TEST_F(FinalInlineTest, enumConstructorAllowsInferenceDespiteOverrides) {
  // enum Foo {
  //   A;
  //   static int observed;
  //   final int count;
  //   Foo() { count = 7; }  // javac calls super(name, ordinal) first
  //   public String toString() { observed = count; return null; }
  // }
  // Enum(String, int) is a constructor of an external class, but it only
  // stores the name and the ordinal, so every read of count sees 7.
  create_enum();
  m_cc->set_super(type::java_lang_Enum());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (private constructor) "LFoo;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* to_string = assembler::method_from_string(R"(
    (method (public) "LFoo;.toString:()Ljava/lang/String;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (const v1 0)
       (return-object v1)))
  )");
  m_cc->add_method(to_string);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest,
       externalConstructorWithEnumConstructorSignatureBlocksInference) {
  // class Foo extends ExtNamed {
  //   static int observed;
  //   final int count;
  //   Foo(String name, int index) { super(name, index); count = 7; }
  //   public void hook() { observed = count; }
  // }
  // ExtNamed(String, int), an external constructor, may call hook() while
  // count is still 0. Only the constructor of java.lang.Enum is known to do
  // nothing with the object but store its own fields; another class's
  // constructor with the same parameters is not.
  auto* ext_type = DexType::make_type("LExtNamed;");
  ClassCreator ext_cc(ext_type);
  ext_cc.set_super(type::java_lang_Object());
  ext_cc.set_external();
  add_external_method(&ext_cc, "LExtNamed;.<init>:(Ljava/lang/String;I)V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  add_external_method(&ext_cc, "LExtNamed;.hook:()V", ACC_PUBLIC,
                      /* is_virtual */ true);
  auto* ext = ext_cc.create();
  m_cc->set_super(ext->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "LExtNamed;.<init>:(Ljava/lang/String;I)V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LFoo;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(hook);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(hook->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(hook->get_code()), original);
}

TEST_F(FinalInlineTest, enumConstructorOfMissingEnumClassBlocksInference) {
  // enum Foo {
  //   A;
  //   static int observed;
  //   final int count;
  //   Foo() { Probe.record(this); count = 7; }
  //   public String toString() { observed = count; return null; }
  // }
  // class Probe { static void record(Object x) { x.toString(); } }
  // Like enumConstructorAllowsInferenceDespiteOverrides, but java.lang.Enum is
  // missing from the input, so the class definitions do not show that a Foo
  // is an Object. The check trusts the call of Enum's constructor by its
  // method reference, although it does not resolve. Because a superclass of
  // Foo is missing, the check counts Object as a possible supertype of Foo,
  // so it follows x.toString() in record(), which reads count while it is
  // still 0, and keeps every read of count.
  m_cc->set_super(type::java_lang_Enum());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (private constructor) "LFoo;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (invoke-static (v0) "LProbe;.record:(Ljava/lang/Object;)V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* to_string = assembler::method_from_string(R"(
    (method (public) "LFoo;.toString:()Ljava/lang/String;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (const v1 0)
       (return-object v1)))
  )");
  m_cc->add_method(to_string);
  auto* cls = m_cc->create();
  ClassCreator probe_cc(DexType::make_type("LProbe;"));
  probe_cc.set_super(type::java_lang_Object());
  probe_cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LProbe;.record:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (invoke-virtual (v0) "Ljava/lang/Object;.toString:()Ljava/lang/String;")
       (return-void)))
  )"));
  auto* probe = probe_cc.create();
  const auto original = assembler::to_s_expr(to_string->get_code());

  run({cls, probe}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(to_string->get_code()), original);
}

TEST_F(FinalInlineTest, unresolvedEnumConstructorAllowsInference) {
  // Like enumConstructorAllowsInferenceDespiteOverrides, but the definition of
  // java.lang.Enum declares no constructor, so the call of Enum(String, int)
  // does not resolve. The check recognizes the constructor by its method
  // reference, so every read of count still sees 7.
  ClassCreator enum_cc(type::java_lang_Enum());
  enum_cc.set_super(type::java_lang_Object());
  enum_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  enum_cc.set_external();
  enum_cc.create();
  m_cc->set_super(type::java_lang_Enum());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (private constructor) "LFoo;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, enumConstructorOfMissingEnumClassAllowsInference) {
  // Like unresolvedEnumConstructorAllowsInference, but java.lang.Enum is
  // missing from the input. The check recognizes Enum's constructor by its
  // method reference alone, so with no other call on the object every read of
  // count still sees 7.
  m_cc->set_super(type::java_lang_Enum());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (private constructor) "LFoo;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, enumConstantWithBodyAllowsInference) {
  // enum Foo {
  //   A {
  //     final int extra;
  //     { extra = 1; }
  //     int extra() { return extra; }
  //   };
  //   final int count;
  //   Foo() { count = 7; }
  //   int extra() { return 0; }
  // }
  // javac compiles A's body to a class Foo$1 extends Foo, whose constructor
  // calls Foo(String, int), which calls Enum(String, int), and then sets
  // extra. None of them runs code that reads extra or count, so every read of
  // extra sees 1, which the check finds only by following Foo$1() into Foo()
  // and Enum().
  create_enum();
  m_cc->set_super(type::java_lang_Enum());
  m_cc->set_access(ACC_PUBLIC | ACC_ABSTRACT | ACC_ENUM);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (constructor) "LFoo;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public) "LFoo;.extra:()I"
      ((load-param-object v0)
       (const v1 0)
       (return v1)))
  )"));
  auto* cls = m_cc->create();
  ClassCreator body_cc(DexType::make_type("LFoo$1;"));
  body_cc.set_super(cls->get_type());
  body_cc.set_access(ACC_FINAL | ACC_ENUM);
  body_cc.add_field(DexField::make_field("LFoo$1;.extra:I")
                        ->make_concrete(ACC_PUBLIC | ACC_FINAL));
  body_cc.add_method(assembler::method_from_string(R"(
    (method (constructor) "LFoo$1;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "LFoo;.<init>:(Ljava/lang/String;I)V")
       (const v3 1)
       (iput v3 v0 "LFoo$1;.extra:I")
       (return-void)))
  )"));
  auto* extra = assembler::method_from_string(R"(
    (method (public) "LFoo$1;.extra:()I"
      ((load-param-object v0)
       (iget v0 "LFoo$1;.extra:I")
       (move-result-pseudo v1)
       (return v1)))
  )");
  body_cc.add_method(extra);
  auto* body = body_cc.create();

  run({cls, body}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 1)
      (return v1)
    )
  )");
  EXPECT_CODE_EQ(extra->get_code(), expected.get());
}

// Like FinalInlineTest, but java.lang.Object declares no constructor, so a
// call of `Object()` does not resolve.
struct FinalInlineWithoutObjectConstructorTest : public FinalInlineTest {
  void SetUp() override {
    create_object_class();
    auto* foo_type = DexType::make_type("LFoo;");
    m_cc = std::make_unique<ClassCreator>(foo_type);
    m_cc->set_super(type::java_lang_Object());
  }
};

TEST_F(FinalInlineWithoutObjectConstructorTest,
       unresolvedObjectConstructorAllowsInference) {
  // Like objectConstructorAllowsInferenceDespiteOverrides, but `Object()` does
  // not resolve. The check recognizes it by its method reference, so every
  // read of count still sees 7.
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* to_string = assembler::method_from_string(R"(
    (method (public) "LFoo;.toString:()Ljava/lang/String;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (const v1 0)
       (return-object v1)))
  )");
  m_cc->add_method(to_string);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, objectConstructorAllowsInferenceDespiteOverrides) {
  // class Foo {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public String toString() { observed = count; return null; }
  // }
  // Foo overrides Object.toString(), but Object's constructor runs no code, so
  // every read of count sees 7.
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* to_string = assembler::method_from_string(R"(
    (method (public) "LFoo;.toString:()Ljava/lang/String;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (const v1 0)
       (return-object v1)))
  )");
  m_cc->add_method(to_string);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, objectPassedAsOtherInterfaceBlocksInference) {
  // Java-like generated code: javac would need a cast to J, which would fail
  // for a Foo. The dex has no such cast, and the verifier accepts any
  // reference as a J:
  //   interface J {}
  //   class Worker {
  //     void observe(J j) { Foo.observed = ((Foo) j).count; }
  //   }
  //   class Foo {
  //     static int observed;
  //     final int count;
  //     Foo(Worker w) { pass(w, this); count = 7; }
  //     static void pass(Worker w, Foo foo) { w.observe(foo); }  // sees 0
  //   }
  // Worker is not one of the types the object may have, and Foo does not
  // implement J.
  auto* j_type = DexType::make_type("LJ;");
  ClassCreator j_cc(j_type);
  j_cc.set_super(type::java_lang_Object());
  j_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* j = j_cc.create();
  auto* worker_type = DexType::make_type("LWorker;");
  ClassCreator worker_cc(worker_type);
  worker_cc.set_super(type::java_lang_Object());
  auto* observe = assembler::method_from_string(R"(
    (method (public) "LWorker;.observe:(LJ;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (check-cast v1 "LFoo;")
       (move-result-pseudo-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v2)
       (sput v2 "LFoo;.observed:I")
       (return-void)))
  )");
  worker_cc.add_method(observe);
  auto* worker = worker_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LWorker;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v1 v0) "LFoo;.pass:(LWorker;LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_pass = assembler::method_from_string(R"(
    (method (public static) "LFoo;.pass:(LWorker;LFoo;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-virtual (v0 v1) "LWorker;.observe:(LJ;)V")
       (return-void)))
  )");
  m_cc->add_method(foo_pass);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({j, worker, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, subclassMethodCalledInCalleeBlocksInference) {
  // class Foo {
  //   static int observed;
  //   final int count;
  //   Foo() { log(this); count = 7; }
  //   static void log(Foo foo) { ((Sub) foo).hook(); }
  // }
  // class Sub extends Foo {
  //   void hook() { observed = count; }  // 0 while new Sub() runs Foo()
  // }
  // The constructor also runs when a Sub is built, so the call on Sub may
  // receive the object.
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.log:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_log = assembler::method_from_string(R"(
    (method (public static) "LFoo;.log:(LFoo;)V"
      ((load-param-object v0)
       (check-cast v0 "LSub;")
       (move-result-pseudo-object v0)
       (invoke-virtual (v0) "LSub;.hook:()V")
       (return-void)))
  )");
  m_cc->add_method(foo_log);
  auto* cls = m_cc->create();
  auto* sub_type = DexType::make_type("LSub;");
  ClassCreator sub_cc(sub_type);
  sub_cc.set_super(cls->get_type());
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LSub;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  sub_cc.add_method(hook);
  auto* sub = sub_cc.create();
  const auto original = assembler::to_s_expr(hook->get_code());

  run({cls, sub}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(hook->get_code()), original);
}

TEST_F(FinalInlineTest, subclassArgumentInCalleeBlocksInference) {
  // class Sink { void observe(Sub s) { Foo.observed = s.count; } }
  // class Foo {
  //   static Sink sink;
  //   static int observed;
  //   final int count;
  //   Foo() { log(this); count = 7; }
  //   static void log(Foo foo) { sink.observe((Sub) foo); }
  // }
  // class Sub extends Foo {}
  // The constructor also runs when a Sub is built, so a parameter of type Sub
  // may receive the object, although the receiver of the call cannot.
  auto* sink_type = DexType::make_type("LSink;");
  ClassCreator sink_cc(sink_type);
  sink_cc.set_super(type::java_lang_Object());
  auto* sink_observe = assembler::method_from_string(R"(
    (method (public) "LSink;.observe:(LSub;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v2)
       (sput v2 "LFoo;.observed:I")
       (return-void)))
  )");
  sink_cc.add_method(sink_observe);
  auto* sink = sink_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  create_field_with_zero_value("LFoo;.sink:LSink;", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.log:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_log = assembler::method_from_string(R"(
    (method (public static) "LFoo;.log:(LFoo;)V"
      ((load-param-object v0)
       (sget-object "LFoo;.sink:LSink;")
       (move-result-pseudo-object v1)
       (check-cast v0 "LSub;")
       (move-result-pseudo-object v0)
       (invoke-virtual (v1 v0) "LSink;.observe:(LSub;)V")
       (return-void)))
  )");
  m_cc->add_method(foo_log);
  auto* cls = m_cc->create();
  auto* sub_type = DexType::make_type("LSub;");
  ClassCreator sub_cc(sub_type);
  sub_cc.set_super(cls->get_type());
  auto* sub = sub_cc.create();
  const auto original = assembler::to_s_expr(sink_observe->get_code());

  run({sink, cls, sub}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(sink_observe->get_code()), original);
}

TEST_F(FinalInlineTest, subclassInterfaceMethodCalledInCalleeBlocksInference) {
  // interface SubI { void hook(); }
  // class Foo {
  //   static int observed;
  //   final int count;
  //   Foo() { log(this); count = 7; }
  //   static void log(Foo foo) { ((SubI) foo).hook(); }
  // }
  // class Sub extends Foo implements SubI {
  //   public void hook() { observed = count; }  // 0 while new Sub() runs Foo()
  // }
  // Only the subclass implements SubI, so the object may be a SubI and the
  // interface call may receive it.
  auto* intf_type = DexType::make_type("LSubI;");
  ClassCreator intf_cc(intf_type);
  intf_cc.set_super(type::java_lang_Object());
  intf_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* hook_ref = DexMethod::make_method("LSubI;.hook:()V");
  auto* abstract_hook =
      hook_ref->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
  intf_cc.add_method(abstract_hook);
  auto* intf = intf_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.log:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_log = assembler::method_from_string(R"(
    (method (public static) "LFoo;.log:(LFoo;)V"
      ((load-param-object v0)
       (check-cast v0 "LSubI;")
       (move-result-pseudo-object v0)
       (invoke-interface (v0) "LSubI;.hook:()V")
       (return-void)))
  )");
  m_cc->add_method(foo_log);
  auto* cls = m_cc->create();
  auto* sub_type = DexType::make_type("LSub;");
  ClassCreator sub_cc(sub_type);
  sub_cc.set_super(cls->get_type());
  sub_cc.add_interface(intf->get_type());
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LSub;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  sub_cc.add_method(hook);
  auto* sub = sub_cc.create();
  const auto original = assembler::to_s_expr(hook->get_code());

  run({intf, cls, sub}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(hook->get_code()), original);
}

TEST_F(FinalInlineTest,
       subclassInterfaceMethodCalledInSuperclassConstructorBlocksInference) {
  // interface SubI { void hook(); }
  // class Base { Base() { if (this instanceof SubI) ((SubI) this).hook(); } }
  // class Foo extends Base {
  //   static int observed;
  //   final int count;
  //   Foo() { super(); count = 7; }
  // }
  // class Sub extends Foo implements SubI {
  //   public void hook() { observed = count; }  // 0 while new Sub() runs Foo()
  // }
  // Like subclassInterfaceMethodCalledInCalleeBlocksInference, but the
  // interface call is in the superclass constructor that Foo() calls.
  auto* intf_type = DexType::make_type("LSubI;");
  ClassCreator intf_cc(intf_type);
  intf_cc.set_super(type::java_lang_Object());
  intf_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* hook_ref = DexMethod::make_method("LSubI;.hook:()V");
  auto* abstract_hook =
      hook_ref->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
  intf_cc.add_method(abstract_hook);
  auto* intf = intf_cc.create();

  auto* base_type = DexType::make_type("LBase;");
  ClassCreator base_cc(base_type);
  base_cc.set_super(type::java_lang_Object());
  base_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (instance-of v0 "LSubI;")
       (move-result-pseudo v1)
       (if-eqz v1 :done)
       (check-cast v0 "LSubI;")
       (move-result-pseudo-object v2)
       (invoke-interface (v2) "LSubI;.hook:()V")
       (:done)
       (return-void)))
  )"));
  auto* base = base_cc.create();

  m_cc->set_super(base->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* cls = m_cc->create();
  auto* sub_type = DexType::make_type("LSub;");
  ClassCreator sub_cc(sub_type);
  sub_cc.set_super(cls->get_type());
  sub_cc.add_interface(intf->get_type());
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LSub;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  sub_cc.add_method(hook);
  auto* sub = sub_cc.create();
  const auto original = assembler::to_s_expr(hook->get_code());

  run({intf, base, cls, sub}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(hook->get_code()), original);
}

TEST_F(FinalInlineTest, objectPassedAsMissingTypeInCalleeBlocksInference) {
  // Like objectPassedAsOtherInterfaceBlocksInference, but observe() takes a
  // MissingIntf, which is missing from the input and so may be an interface:
  //   class Worker {
  //     void observe(MissingIntf m) { Foo.observed = ((Foo) m).count; }
  //   }
  //   class Foo {
  //     static int observed;
  //     final int count;
  //     Foo(Worker w) { pass(w, this); count = 7; }
  //     static void pass(Worker w, Foo foo) { w.observe(foo); }  // sees 0
  //   }
  auto* worker_type = DexType::make_type("LWorker;");
  ClassCreator worker_cc(worker_type);
  worker_cc.set_super(type::java_lang_Object());
  auto* observe = assembler::method_from_string(R"(
    (method (public) "LWorker;.observe:(LMissingIntf;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (check-cast v1 "LFoo;")
       (move-result-pseudo-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v2)
       (sput v2 "LFoo;.observed:I")
       (return-void)))
  )");
  worker_cc.add_method(observe);
  auto* worker = worker_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LWorker;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v1 v0) "LFoo;.pass:(LWorker;LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_pass = assembler::method_from_string(R"(
    (method (public static) "LFoo;.pass:(LWorker;LFoo;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-virtual (v0 v1) "LWorker;.observe:(LMissingIntf;)V")
       (return-void)))
  )");
  m_cc->add_method(foo_pass);
  auto* cls = m_cc->create();
  ASSERT_EQ(type_class(DexType::get_type("LMissingIntf;")), nullptr);
  const auto original = assembler::to_s_expr(observe->get_code());

  run({worker, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, callSiteInCalleeTakingOtherInterfaceBlocksInference) {
  // Tool-generated:
  //   interface J {}
  //   class Foo {
  //     final int count;
  //     Foo() { log(this); count = 7; }
  //     static void log(Foo foo) { <invoke-custom of a call site>(foo); }
  //   }
  // The call site's parameter type is J. Foo does not implement J, but the
  // verifier accepts any reference as a J, so the call site's target may
  // receive the object and read count while it is still 0.
  auto* j_type = DexType::make_type("LJ;");
  ClassCreator j_cc(j_type);
  j_cc.set_super(type::java_lang_Object());
  j_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* j = j_cc.create();

  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.log:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* log = assembler::method_from_string(R"(
    (method (public static) "LFoo;.log:(LFoo;)V"
      ((load-param-object v0)
       (invoke-static (v0) "LFoo;.placeholder:(LJ;)V")
       (return-void)))
  )");
  redex::make_invoke_custom(log->get_code(), "log", "(LJ;)V");
  m_cc->add_method(log);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({j, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest,
       objectPassedThroughVarargsToExternalMethodInCalleeBlocksInference) {
  // class Foo {
  //   static int observed;
  //   final int count;
  //   Foo() { log(this); count = 7; }
  //   static void log(Foo foo) { String.format("%s", foo); }
  //   public String toString() { observed = count; return ""; }  // 0
  // }
  // String.format receives the object inside the Object[] that javac builds
  // for its varargs, and calls toString() on it.
  ClassCreator string_cc(type::java_lang_String());
  string_cc.set_super(type::java_lang_Object());
  string_cc.set_access(ACC_PUBLIC | ACC_FINAL);
  string_cc.set_external();
  add_external_method(&string_cc,
                      "Ljava/lang/String;.format:(Ljava/lang/String;"
                      "[Ljava/lang/Object;)Ljava/lang/String;",
                      ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);
  string_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.log:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_log = assembler::method_from_string(R"(
    (method (public static) "LFoo;.log:(LFoo;)V"
      ((load-param-object v0)
       (const v1 1)
       (new-array v1 "[Ljava/lang/Object;")
       (move-result-pseudo-object v2)
       (const v1 0)
       (aput-object v0 v2 v1)
       (const-string "%s")
       (move-result-pseudo-object v3)
       (invoke-static (v3 v2) "Ljava/lang/String;.format:(Ljava/lang/String;[Ljava/lang/Object;)Ljava/lang/String;")
       (return-void)))
  )");
  m_cc->add_method(foo_log);
  auto* to_string = assembler::method_from_string(R"(
    (method (public) "LFoo;.toString:()Ljava/lang/String;"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (const-string "")
       (move-result-pseudo-object v1)
       (return-object v1)))
  )");
  m_cc->add_method(to_string);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(to_string->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(to_string->get_code()), original);
}

TEST_F(FinalInlineTest, objectInNestedArrayPassedByCalleeBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { log(this); count = 7; }
  //   static void log(Foo foo) { ExtConsumer.consume(new Object[][] {{foo}}); }
  //   static int getCount(Foo foo) { return foo.count; }
  // }
  // ExtConsumer is missing from the input; its consume() may take foo out of
  // the inner array, pass it to getCount() and read 0. log() passes the object
  // only inside the inner array, so the call is followed because a nested
  // array counts by its innermost element type, Object.
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.log:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_log = assembler::method_from_string(R"(
    (method (public static) "LFoo;.log:(LFoo;)V"
      ((load-param-object v0)
       (const v1 1)
       (const v2 0)
       (new-array v1 "[Ljava/lang/Object;")
       (move-result-pseudo-object v3)
       (aput-object v0 v3 v2)
       (new-array v1 "[[Ljava/lang/Object;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (invoke-static (v4) "LExtConsumer;.consume:([[Ljava/lang/Object;)V")
       (return-void)))
  )");
  m_cc->add_method(foo_log);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, readThroughReferenceSavedByCalleeBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { save(this); Registry.observe(); count = 7; }  // observe() sees 0
  //   static void save(Foo foo) { Registry.saved = foo; }
  // }
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.save:(LFoo;)V")
       (invoke-static () "LRegistry;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.save:(LFoo;)V"
      ((load-param-object v0)
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       readThroughReferenceSavedByAllowlistedCalleeBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { save(this); Registry.observe(); count = 7; }
  //   static void save(Foo foo) { Registry.saved = foo; }
  // }
  // save() stores the object in Registry.saved, and observe() reads count
  // through Registry.saved before Foo() sets count, so observe() must see 0.
  // The config allowlists save, but that exempts only the field reads in its
  // code: the store is still checked.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.save:(LFoo;)V")
       (invoke-static () "LRegistry;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.save:(LFoo;)V"
      ((load-param-object v0)
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr, /* create_init_class_insns */ false,
      {"save"});

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, readThroughThrownObjectBlocksInference) {
  // Defensive: a call of the framework's Throwable constructor, which Redex
  // has no code for, would already make every field ineligible. So the test
  // defines java.lang.Throwable with a constructor body, and only the throw
  // keeps the read of count.
  // class Foo extends Throwable {
  //   final int count;
  //   Foo() {
  //     try { Thrower.run(this); } catch (Foo e) { Registry.saved = e; }
  //     Registry.observe();  // reads Registry.saved.count, which is still 0
  //     count = 7;
  //   }
  // }
  // class Thrower { static void run(Foo foo) throws Foo { throw foo; } }
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  ClassCreator throwable_cc(type::java_lang_Throwable());
  throwable_cc.set_super(type::java_lang_Object());
  throwable_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "Ljava/lang/Throwable;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (return-void)))
  )"));
  classes.push_back(throwable_cc.create());
  ClassCreator thrower_cc(DexType::make_type("LThrower;"));
  thrower_cc.set_super(type::java_lang_Object());
  thrower_cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LThrower;.run:(LFoo;)V"
      ((load-param-object v0)
       (throw v0)))
  )"));
  classes.push_back(thrower_cc.create());
  m_cc->set_super(type::java_lang_Throwable());
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Throwable;.<init>:()V")
       (.try_start a)
       (invoke-static (v0) "LThrower;.run:(LFoo;)V")
       (.try_end a)
       (:after)
       (invoke-static () "LRegistry;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)
       (.catch (a) "LFoo;")
       (move-exception v1)
       (sput-object v1 "LRegistry;.saved:LFoo;")
       (goto :after)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, readThroughReturnedReferenceBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() {
  //     Registry.saved = Registry.same(this);
  //     Registry.observe();  // sees 0
  //     count = 7;
  //   }
  // }
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LRegistry;.same:(LFoo;)LFoo;")
       (move-result-object v1)
       (sput-object v1 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, readThroughElementOfReturnedArrayBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() {
  //     Registry.saved = Wrapper.wrap(this)[0];
  //     Registry.observe();  // reads saved.count: 0
  //     count = 7;
  //   }
  // }
  // class Wrapper { static Foo[] wrap(Foo foo) { return new Foo[] {foo}; } }
  // The constructor does not take a value loaded from the returned array to
  // be the object. The store of foo into the new array in wrap() is what
  // keeps the read of count.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  ClassCreator wrapper_cc(DexType::make_type("LWrapper;"));
  wrapper_cc.set_super(type::java_lang_Object());
  wrapper_cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LWrapper;.wrap:(LFoo;)[LFoo;"
      ((load-param-object v0)
       (const v1 1)
       (new-array v1 "[LFoo;")
       (move-result-pseudo-object v2)
       (const v3 0)
       (aput-object v0 v2 v3)
       (return-object v2)))
  )"));
  classes.push_back(wrapper_cc.create());
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LWrapper;.wrap:(LFoo;)[LFoo;")
       (move-result-object v1)
       (const v2 0)
       (aget-object v1 v2)
       (move-result-pseudo-object v1)
       (sput-object v1 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, callOnReturnedReferenceBlocksInference) {
  // class Foo {
  //   static int observed;
  //   final int count;
  //   Foo() { same(this).read(); count = 7; }
  //   static Foo same(Foo foo) { return foo; }
  //   void read() { observed = count; }  // count is 0
  // }
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.same:(LFoo;)LFoo;")
       (move-result-object v1)
       (invoke-virtual (v1) "LFoo;.read:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.same:(LFoo;)LFoo;"
      ((load-param-object v0)
       (return-object v0)))
  )"));
  auto* read = assembler::method_from_string(R"(
    (method (public) "LFoo;.read:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(read);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(read->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, readThroughReferenceOfMissingSupertypeBlocksInference) {
  // MissingChild extends Parent, but the input has neither definition:
  // class Foo implements MissingChild {
  //   final int count;
  //   Foo() {
  //     Keeper.held = Keeper.asParent(this);  // a Parent, which may be this
  //     Keeper.observe();                     // reads ((Foo) held).count: 0
  //     count = 7;
  //   }
  // }
  ClassCreator keeper_cc(DexType::make_type("LKeeper;"));
  keeper_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LKeeper;.held:LParent;", &keeper_cc);
  create_field_with_zero_value("LKeeper;.seen:I", &keeper_cc);
  keeper_cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LKeeper;.asParent:(Ljava/lang/Object;)LParent;"
      ((load-param-object v0)
       (check-cast v0 "LParent;")
       (move-result-pseudo-object v0)
       (return-object v0)))
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LKeeper;.observe:()V"
      ((sget-object "LKeeper;.held:LParent;")
       (move-result-pseudo-object v0)
       (check-cast v0 "LFoo;")
       (move-result-pseudo-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LKeeper;.seen:I")
       (return-void)))
  )");
  keeper_cc.add_method(observe);
  auto* keeper = keeper_cc.create();

  m_cc->add_interface(DexType::make_type("LMissingChild;"));
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LKeeper;.asParent:(Ljava/lang/Object;)LParent;")
       (move-result-object v1)
       (sput-object v1 "LKeeper;.held:LParent;")
       (invoke-static () "LKeeper;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({keeper, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       readThroughReferenceReturnedAsOtherInterfaceBlocksInference) {
  // Java-like generated code: javac would need a cast to J in asJ(), which
  // would fail for a Foo. The dex has no such cast, and the verifier accepts
  // any reference as a J:
  //   interface J {}
  //   class Keeper {
  //     static Object held;
  //     static int seen;
  //     static J asJ(Foo foo) { return foo; }
  //     static void observe() { seen = ((Foo) held).count; }
  //   }
  //   class Foo {
  //     final int count;
  //     Foo() {
  //       Keeper.held = Keeper.asJ(this);  // the Foo itself
  //       Keeper.observe();                // reads count, which is still 0
  //       count = 7;
  //     }
  //   }
  ClassCreator j_cc(DexType::make_type("LJ;"));
  j_cc.set_super(type::java_lang_Object());
  j_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* j = j_cc.create();
  ClassCreator keeper_cc(DexType::make_type("LKeeper;"));
  keeper_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LKeeper;.held:Ljava/lang/Object;", &keeper_cc);
  create_field_with_zero_value("LKeeper;.seen:I", &keeper_cc);
  keeper_cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LKeeper;.asJ:(LFoo;)LJ;"
      ((load-param-object v0)
       (return-object v0)))
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LKeeper;.observe:()V"
      ((sget-object "LKeeper;.held:Ljava/lang/Object;")
       (move-result-pseudo-object v0)
       (check-cast v0 "LFoo;")
       (move-result-pseudo-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LKeeper;.seen:I")
       (return-void)))
  )");
  keeper_cc.add_method(observe);
  auto* keeper = keeper_cc.create();

  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LKeeper;.asJ:(LFoo;)LJ;")
       (move-result-object v1)
       (sput-object v1 "LKeeper;.held:Ljava/lang/Object;")
       (invoke-static () "LKeeper;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({j, keeper, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       readThroughReferenceReturnedAsMissingTypeBlocksInference) {
  // Java-like generated code. Missing has no definition in the input, so it
  // may be an interface. The verifier accepts any reference as an interface,
  // so asMissing() can return the Foo itself:
  //   class Keeper {
  //     static Object held;
  //     static int seen;
  //     static Missing asMissing(Foo foo) { return foo; }
  //     static void observe() { seen = ((Foo) held).count; }
  //   }
  //   class Foo {
  //     final int count;
  //     Foo() {
  //       Keeper.held = Keeper.asMissing(this);  // the Foo itself
  //       Keeper.observe();                      // reads count, still 0
  //       count = 7;
  //     }
  //   }
  ClassCreator keeper_cc(DexType::make_type("LKeeper;"));
  keeper_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LKeeper;.held:Ljava/lang/Object;", &keeper_cc);
  create_field_with_zero_value("LKeeper;.seen:I", &keeper_cc);
  keeper_cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LKeeper;.asMissing:(LFoo;)LMissing;"
      ((load-param-object v0)
       (return-object v0)))
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LKeeper;.observe:()V"
      ((sget-object "LKeeper;.held:Ljava/lang/Object;")
       (move-result-pseudo-object v0)
       (check-cast v0 "LFoo;")
       (move-result-pseudo-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LKeeper;.seen:I")
       (return-void)))
  )");
  keeper_cc.add_method(observe);
  auto* keeper = keeper_cc.create();

  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LKeeper;.asMissing:(LFoo;)LMissing;")
       (move-result-object v1)
       (sput-object v1 "LKeeper;.held:Ljava/lang/Object;")
       (invoke-static () "LKeeper;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({keeper, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, objectPassedAsOtherInterfaceStoredBlocksInference) {
  // Java-like generated code: javac would need a cast to J for save(this),
  // which would fail for a Foo. The dex has no such cast, and the verifier
  // accepts any reference as a J:
  //   interface J {}
  //   class Keeper {
  //     static J held;
  //     static int seen;
  //     static void save(J j) { held = j; }
  //     static void observe() { seen = ((Foo) held).count; }
  //   }
  //   class Foo {
  //     final int count;
  //     Foo() {
  //       Keeper.save(this);  // stores the Foo
  //       Keeper.observe();   // reads count, which is still 0
  //       count = 7;
  //     }
  //   }
  ClassCreator j_cc(DexType::make_type("LJ;"));
  j_cc.set_super(type::java_lang_Object());
  j_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* j = j_cc.create();
  ClassCreator keeper_cc(DexType::make_type("LKeeper;"));
  keeper_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LKeeper;.held:LJ;", &keeper_cc);
  create_field_with_zero_value("LKeeper;.seen:I", &keeper_cc);
  keeper_cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LKeeper;.save:(LJ;)V"
      ((load-param-object v0)
       (sput-object v0 "LKeeper;.held:LJ;")
       (return-void)))
  )"));
  auto* observe = assembler::method_from_string(R"(
    (method (public static) "LKeeper;.observe:()V"
      ((sget-object "LKeeper;.held:LJ;")
       (move-result-pseudo-object v0)
       (check-cast v0 "LFoo;")
       (move-result-pseudo-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LKeeper;.seen:I")
       (return-void)))
  )");
  keeper_cc.add_method(observe);
  auto* keeper = keeper_cc.create();

  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LKeeper;.save:(LJ;)V")
       (invoke-static () "LKeeper;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({j, keeper, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       allowlistedCallbackInheritedFromMissingSuperclassBlocksInference) {
  // interface Injectable { void injectMe(Object o); }
  // class Injected extends MissingBase implements Injectable {}
  // class Foo {
  //   static Injectable injector;
  //   final int count;
  //   Foo() { injector.injectMe(this); count = 7; }
  //   static int getCount(Foo foo) { return foo.count; }
  // }
  // MissingBase is missing from the input. The injectMe() that an Injected
  // inherits from it may save the object, so a later read through the saved
  // reference may see 0. The config allowlists injectMe, but that exempts
  // only the field reads in a method's code, and Redex has no code for the
  // injectMe() that the call may run.
  ClassCreator injectable_cc(DexType::make_type("LInjectable;"));
  injectable_cc.set_super(type::java_lang_Object());
  injectable_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  injectable_cc.add_method(
      DexMethod::make_method("LInjectable;.injectMe:(Ljava/lang/Object;)V")
          ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true));
  auto* injectable = injectable_cc.create();

  ClassCreator injected_cc(DexType::make_type("LInjected;"));
  injected_cc.set_super(DexType::make_type("LMissingBase;"));
  injected_cc.add_interface(injectable->get_type());
  auto* injected = injected_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.injector:LInjectable;", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (sget-object "LFoo;.injector:LInjectable;")
       (move-result-pseudo-object v1)
       (invoke-interface (v1 v0) "LInjectable;.injectMe:(Ljava/lang/Object;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({injectable, injected, cls}, /* xstores */ nullptr,
      /* create_init_class_insns */ false, {"injectMe"});

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, missingInterfaceDefinitionBlocksInference) {
  // class Foo implements MissingChild {
  //   static int observed;
  //   final int count;
  //   Foo() { start(this); count = 7; }
  //   static void start(ExtRunnable r) { r.run(); }
  //   public void run() { observed = count; }
  // }
  // MissingChild is missing from the input and extends the external
  // interface ExtRunnable, so nothing in the input says that a Foo is an
  // ExtRunnable. Foo() calls start(this) before it sets count, so run()
  // must see 0.
  ClassCreator runnable_cc(DexType::make_type("LExtRunnable;"));
  runnable_cc.set_super(type::java_lang_Object());
  runnable_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  runnable_cc.set_external();
  auto* ext_run =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LExtRunnable;.run:()V"));
  ext_run->set_access(ACC_PUBLIC | ACC_ABSTRACT);
  ext_run->set_virtual(true);
  ext_run->set_external();
  runnable_cc.add_method(ext_run);
  runnable_cc.create();

  m_cc->add_interface(DexType::make_type("LMissingChild;"));
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.start:(LExtRunnable;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.start:(LExtRunnable;)V"
      ((load-param-object v0)
       (invoke-interface (v0) "LExtRunnable;.run:()V")
       (return-void)))
  )"));
  auto* run_method = assembler::method_from_string(R"(
    (method (public) "LFoo;.run:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(run_method);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(run_method->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(run_method->get_code()), original);
}

TEST_F(FinalInlineTest,
       missingInterfaceReachedThroughStaticHelpersBlocksInference) {
  // class Foo implements MissingChild {
  //   static int observed;
  //   final int count;
  //   Foo() { first(this); count = 7; }
  //   static void first(Foo f) { second(f); }
  //   static void second(ExtRunnable r) { r.run(); }
  //   public void run() { observed = count; }
  // }
  // As in missingInterfaceDefinitionBlocksInference, MissingChild is missing
  // from the input, so at runtime it may extend the external interface
  // ExtRunnable. Here the object reaches r.run() through two static helpers,
  // and second() declares its parameter as ExtRunnable, a type that nothing in
  // the input says a Foo has. Foo() calls first(this) before it sets count, so
  // if r.run() runs Foo.run(), that read must see 0.
  ClassCreator runnable_cc(DexType::make_type("LExtRunnable;"));
  runnable_cc.set_super(type::java_lang_Object());
  runnable_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  runnable_cc.set_external();
  auto* ext_run =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LExtRunnable;.run:()V"));
  ext_run->set_access(ACC_PUBLIC | ACC_ABSTRACT);
  ext_run->set_virtual(true);
  ext_run->set_external();
  runnable_cc.add_method(ext_run);
  runnable_cc.create();

  m_cc->add_interface(DexType::make_type("LMissingChild;"));
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.first:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.first:(LFoo;)V"
      ((load-param-object v0)
       (invoke-static (v0) "LFoo;.second:(LExtRunnable;)V")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.second:(LExtRunnable;)V"
      ((load-param-object v0)
       (invoke-interface (v0) "LExtRunnable;.run:()V")
       (return-void)))
  )"));
  auto* run_method = assembler::method_from_string(R"(
    (method (public) "LFoo;.run:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(run_method);
  auto* cls = m_cc->create();
  ASSERT_EQ(type_class(DexType::get_type("LMissingChild;")), nullptr);
  const auto original = assembler::to_s_expr(run_method->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(run_method->get_code()), original);
}

TEST_F(FinalInlineTest,
       missingSuperinterfaceOfMissingInterfaceBlocksInference) {
  // class Foo implements MissingChild {
  //   static int observed;
  //   final int count;
  //   Foo() { start(this); count = 7; }
  //   static void start(MissingParent p) { p.run(); }
  //   public void run() { observed = count; }
  // }
  // MissingChild extends MissingParent, and both are missing from the input,
  // so nothing in the input says that a Foo is a MissingParent. Foo() calls
  // start(this) before it sets count, so run() must see 0.
  m_cc->add_interface(DexType::make_type("LMissingChild;"));
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.start:(LMissingParent;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.start:(LMissingParent;)V"
      ((load-param-object v0)
       (invoke-interface (v0) "LMissingParent;.run:()V")
       (return-void)))
  )"));
  auto* run_method = assembler::method_from_string(R"(
    (method (public) "LFoo;.run:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(run_method);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(run_method->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(run_method->get_code()), original);
}

TEST_F(FinalInlineTest, staticCallThatCannotReceiveObjectKeepsFieldEligible) {
  // interface Listener {
  //   void run();
  // }
  // class Listeners {
  //   static Listener instance;
  //   static void fire() { instance.run(); }
  // }
  // class Foo implements Listener {
  //   final int count;
  //   Foo() { helper(this); count = 7; }
  //   static void helper(Foo foo) { Listeners.fire(); }
  //   public void run() {}
  // }
  // fire() has no parameters, and no code stores the Foo under construction,
  // so fire() cannot get it. Its call instance.run() therefore never runs on
  // that Foo, although instance, a Listener, may hold another Foo. The call
  // of fire() has neither a receiver nor parameters, so the check skips it
  // and never reaches the abstract Listener.run(), which has no code and
  // would make the check give up on Foo.
  ClassCreator listener_cc(DexType::make_type("LListener;"));
  listener_cc.set_super(type::java_lang_Object());
  listener_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  listener_cc.add_method(
      DexMethod::make_method("LListener;.run:()V")
          ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true));
  auto* listener = listener_cc.create();
  ClassCreator listeners_cc(DexType::make_type("LListeners;"));
  listeners_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LListeners;.instance:LListener;",
                               &listeners_cc);
  listeners_cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LListeners;.fire:()V"
      ((sget-object "LListeners;.instance:LListener;")
       (move-result-pseudo-object v0)
       (invoke-interface (v0) "LListener;.run:()V")
       (return-void)))
  )"));
  auto* listeners = listeners_cc.create();

  m_cc->add_interface(listener->get_type());
  auto* count = DexField::make_field("LFoo;.count:I")
                    ->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(count);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.helper:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.helper:(LFoo;)V"
      ((load-param-object v0)
       (invoke-static () "LListeners;.fire:()V")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public) "LFoo;.run:()V"
      ((load-param-object v0)
       (return-void)))
  )"));
  auto* cls = m_cc->create();
  const Scope scope{listener, listeners, cls};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto eligible =
      constant_propagation::gather_safely_inferable_ifield_candidates(
          scope,
          constant_propagation::gather_constructor_only_ifields(
              scope, local_pointers::analyze_constructors(scope, {}),
              method::gather_method_handle_pins(scope)),
          {}, *method_override_graph::build_graph(scope));
  EXPECT_EQ(eligible.count(count), 1u);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
}

TEST_F(FinalInlineTest, readAfterEscapeOfStoredFieldAllowsInference) {
  // class Foo {
  //   final int count;
  //   private int other;  // non-final, never stored
  //   Foo() {
  //     count = 7;
  //     Registry.saved = this;
  //     Registry.observe();  // reads Registry.saved.count, already 7
  //   }
  // }
  // Nothing stores `count` after `this` escapes, so observe() reads 7. Nothing
  // stores `other`, so getOther() reads 0.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  add_instance_field("LFoo;.other:I");
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (return-void)))
  )"));
  auto* other_reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getOther:(LFoo;)I"
      ((load-param-object v0)
       (iget v0 "LFoo;.other:I")
       (move-result-pseudo v0)
       (return v0)))
  )");
  m_cc->add_method(other_reader);
  classes.push_back(m_cc->create());

  run(classes, /* xstores */ nullptr);

  auto expected = make_inlined_observe_code(7);
  EXPECT_CODE_EQ(observe->get_code(), expected.get());
  auto other_expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 0)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(other_reader->get_code(), other_expected.get());
}

TEST_F(FinalInlineTest, callReadingFieldAfterItsStoreAllowsInference) {
  // class Foo {
  //   final int count;
  //   Foo() { count = 7; getCount(this); }
  //   static int getCount(Foo foo) { return foo.count; }  // sees 7
  // }
  std::vector<DexClass*> classes;
  add_count_field();
  auto* reader = add_count_reader();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (invoke-static (v0) "LFoo;.getCount:(LFoo;)I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());

  run(classes, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, storeOfSameValueAfterEscapeAllowsInference) {
  // Java-like code: javac would not let the constructor store the final
  // field `count` twice; dex allows it:
  // class Foo {
  //   final int count;
  //   Foo() {
  //     count = 7;
  //     Registry.saved = this;
  //     Registry.observe();
  //     count = 7;
  //   }
  // }
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());

  run(classes, /* xstores */ nullptr);

  auto expected = make_inlined_observe_code(7);
  EXPECT_CODE_EQ(observe->get_code(), expected.get());
}

TEST_F(FinalInlineTest, escapeBeforeAlwaysThrowingCodeBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo(boolean a) {
  //     if (a) {
  //       count = 2;
  //       Registry.saved = this;
  //       Registry.observe();     // reads 2
  //       ((String) null).length();  // always throws
  //     } else {
  //       count = 1;
  //     }
  //   }
  // }
  // No store follows the escape, and the CFG lets it reach the return, but
  // constant propagation proves that the call on null throws, so the value
  // at the end of construction is 1.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Z)V"
      ((load-param-object v0)
       (load-param v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (if-eqz v1 :else)
       (const v2 2)
       (iput v2 v0 "LFoo;.count:I")
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v3 0)
       (invoke-virtual (v3) "Ljava/lang/String;.length:()I")
       (return-void)
       (:else)
       (const v2 1)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, storeInHandlerAfterEscapeBlocksInference) {
  // Java-like code: javac would not let the constructor store the final
  // field `count` more than once; dex allows it:
  // class Foo {
  //   final int count;
  //   Foo() {
  //     count = 7;
  //     try {
  //       Registry.saved = this;
  //       Registry.observe();
  //     } catch (Throwable t) {
  //       count = 8;
  //       Registry.observe();  // reads 8
  //       ((String) null).length();  // always throws
  //     }
  //   }
  // }
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (.try_start a)
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (.try_end a)
       (return-void)
       (.catch (a))
       (move-exception v2)
       (const v1 8)
       (iput v1 v0 "LFoo;.count:I")
       (invoke-static () "LRegistry;.observe:()V")
       (const v3 0)
       (invoke-virtual (v3) "Ljava/lang/String;.length:()I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, escapeInLoopBeforeStoreBlocksInference) {
  // Java-like code: javac would not let the constructor store the final
  // field `count` more than once; dex allows it:
  // class Foo {
  //   final int count;
  //   Foo(int n) {
  //     do { Registry.saved = this; Registry.observe(); count = 7; }
  //     while (--n > 0);  // the first observe() reads 0
  //   }
  // }
  // On the first iteration, `count` is still 0 where `this` escapes, not its
  // final value 7.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(I)V"
      ((load-param-object v0)
       (load-param v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (:loop)
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (add-int/lit v1 v1 -1)
       (if-gtz v1 :loop)
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       escapeInNestedRunOfSelfCallingConstructorBlocksInference) {
  // A constructor may call itself on `this`, which javac never emits:
  //   Foo(int n) {
  //     if (n == 0) {
  //       super();
  //       count = 7;
  //       Registry.saved = this;
  //     } else {
  //       this(n - 1);       // the nested run saves `this`
  //       count = 8;
  //       Registry.observe();  // reads 8
  //       count = 7;
  //     }
  //   }
  // The delegating call is itself an observation: the constructor it runs
  // saves `this`. The store of 8 follows it.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(I)V"
      ((load-param-object v0)
       (load-param v1)
       (if-nez v1 :nested)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (return-void)
       (:nested)
       (add-int/lit v3 v1 -1)
       (invoke-direct (v0 v3) "LFoo;.<init>:(I)V")
       (const v2 8)
       (iput v2 v0 "LFoo;.count:I")
       (invoke-static () "LRegistry;.observe:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, sameCallBeforeStoreInOtherBranchBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo(boolean a) {
  //     if (a) {
  //       count = 7;
  //       getCount(this);
  //     } else {
  //       getCount(this);  // reads 0
  //       count = 7;
  //     }
  //   }
  //   static int getCount(Foo foo) { return foo.count; }
  // }
  add_count_field();
  auto* reader = add_count_reader();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Z)V"
      ((load-param-object v0)
       (load-param v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (if-eqz v1 :else)
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (invoke-static (v0) "LFoo;.getCount:(LFoo;)I")
       (return-void)
       (:else)
       (invoke-static (v0) "LFoo;.getCount:(LFoo;)I")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, callReadingOneFieldAllowsInferenceOfAnother) {
  // class Foo {
  //   final int count;
  //   private int other;  // non-final
  //   Foo() { count = 7; getCount(this); other = 3; }
  //   static int getCount(Foo foo) { return foo.count; }  // sees 7
  //   static int getOther(Foo foo) { return foo.other; }
  // }
  // getCount() reads only count, so the call is no observation of other.
  add_count_field();
  add_instance_field("LFoo;.other:I");
  auto* reader = add_count_reader();
  auto* other_reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getOther:(LFoo;)I"
      ((load-param-object v0)
       (iget v0 "LFoo;.other:I")
       (move-result-pseudo v0)
       (return v0)))
  )");
  m_cc->add_method(other_reader);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (invoke-static (v0) "LFoo;.getCount:(LFoo;)I")
       (const v1 3)
       (iput v1 v0 "LFoo;.other:I")
       (return-void)))
  )"));
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
  auto other_expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 3)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(other_reader->get_code(), other_expected.get());
}

TEST_F(FinalInlineTest,
       anonymousClassCapturingObjectAfterStoreAllowsInference) {
  // class Foo {
  //   final int count;
  //   final Object task;
  //   Foo() {
  //     count = 500;
  //     task = new Object() { ... };  // Foo$1 keeps Foo.this
  //   }
  // }
  // Reads of count may start at the call of Foo$1's constructor, which gets
  // the Foo. count already holds 500 there and keeps it, so getCount() reads
  // 500.
  auto* anon = create_capturing_anonymous_class();
  add_count_field();
  add_instance_field("LFoo;.task:Ljava/lang/Object;", ACC_PUBLIC | ACC_FINAL);
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 500)
       (iput v1 v0 "LFoo;.count:I")
       (new-instance "LFoo$1;")
       (move-result-pseudo-object v2)
       (invoke-direct (v2 v0) "LFoo$1;.<init>:(LFoo;)V")
       (iput-object v2 v0 "LFoo;.task:Ljava/lang/Object;")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run_configured_pass({anon, cls});

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 500)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest,
       anonymousClassCapturingObjectBeforeStoreBlocksInference) {
  // class Foo {
  //   static Object saved;
  //   final int count;
  //   Foo() {
  //     saved = new Object() { ... };  // Foo$1 keeps Foo.this
  //     count = 500;
  //   }
  // }
  // Code that gets the Foo through saved may read count while it is 0.
  auto* anon = create_capturing_anonymous_class();
  add_count_field();
  create_field_with_zero_value("LFoo;.saved:Ljava/lang/Object;", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (new-instance "LFoo$1;")
       (move-result-pseudo-object v1)
       (invoke-direct (v1 v0) "LFoo$1;.<init>:(LFoo;)V")
       (sput-object v1 "LFoo;.saved:Ljava/lang/Object;")
       (const v2 500)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run_configured_pass({anon, cls});

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, laterEscapeKeepsEarlierPublishedReadBlocked) {
  // final class Foo extends ExtBase {
  //   static volatile Foo published;
  //   static int seen;
  //   final int count;
  //   Foo() { super(); seen = read(); count = 7; published = this; }
  //   static int read() { return ((Foo) ExtBase.last).count; }
  // }
  // ExtBase() stores the object in ExtBase.last, and read() reads count from
  // there while it is still 0. ExtBase is an external class, so reads may
  // start at the call of ExtBase(), not only at the store to published, where
  // count already holds 7.
  auto* base = create_publishing_base();
  m_cc->set_super(base->get_type());
  m_cc->set_access(ACC_PUBLIC | ACC_FINAL);
  add_count_field();
  create_field_with_zero_value("LFoo;.seen:I", m_cc.get());
  create_field_with_zero_value("LFoo;.published:LFoo;", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_VOLATILE);
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (invoke-static () "LFoo;.read:()I")
       (move-result v1)
       (sput v1 "LFoo;.seen:I")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (sput-object v0 "LFoo;.published:LFoo;")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* read = add_published_count_reader(m_cc.get());
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(read->get_code());

  run_configured_pass({cls});

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, nonFinalFieldOverwrittenBeforeEscapeAllowsInference) {
  // class Foo {
  //   int count;  // not final, so javac accepts both stores
  //   Foo() {
  //     count = 1;
  //     count = 7;
  //     Registry.saved = this;
  //     Registry.observe();
  //   }
  // }
  // count holds 7 from the escape on and keeps it, so observe() and
  // getCount() read 7. The store of 1 happens before any other code could
  // get the object (L17).
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_instance_field("LFoo;.count:I", ACC_PUBLIC);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 1)
       (iput v1 v0 "LFoo;.count:I")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  classes.push_back(m_cc->create());

  run_configured_pass(classes);

  // The configured pass also deletes the load of Registry.saved, whose value
  // is no longer used.
  auto expected_observe = assembler::ircode_from_string(R"(
    (
      (const v1 7)
      (sput v1 "LRegistry;.seen:I")
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(observe->get_code(), expected_observe.get());
  auto expected_reader = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected_reader.get());
}

TEST_F(FinalInlineTest, nonFinalFieldChangedAfterEscapeBlocksInference) {
  // class Foo {
  //   int count;  // not final, so javac accepts all three stores
  //   Foo() {
  //     count = 7;
  //     Registry.saved = this;
  //     Registry.observe();
  //     count = 1;
  //     count = 7;
  //   }
  // }
  // Another thread that gets the object through Registry.saved may read 1,
  // so neither read becomes 7.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_instance_field("LFoo;.count:I", ACC_PUBLIC);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v2 1)
       (iput v2 v0 "LFoo;.count:I")
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  classes.push_back(m_cc->create());
  const auto original_observe = assembler::to_s_expr(observe->get_code());
  const auto original_reader = assembler::to_s_expr(reader->get_code());

  run_configured_pass(classes);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original_observe);
  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original_reader);
}

TEST_F(FinalInlineTest,
       escapeAtEndOfLoopBodyBeforeNextIterationsStoreBlocksInference) {
  // Java-like code: javac would not let the constructor store the final
  // field `count` more than once; dex allows it:
  // class Foo {
  //   final int count;
  //   Foo(int n) {
  //     count = 7;
  //     do {
  //       count = 8;
  //       Registry.observe();  // from the second iteration on, reads 8
  //       count = 7;
  //       Registry.saved = this;
  //     } while (--n > 0);
  //   }
  // }
  // count holds its final value 7 where `this` escapes, but if the loop
  // repeats, the next iteration stores 8 after that point. On the first
  // iteration, observe() reads Registry.saved before this constructor
  // stores into it.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(I)V"
      ((load-param-object v0)
       (load-param v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (:loop)
       (const v3 8)
       (iput v3 v0 "LFoo;.count:I")
       (invoke-static () "LRegistry;.observe:()V")
       (iput v2 v0 "LFoo;.count:I")
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (add-int/lit v1 v1 -1)
       (if-gtz v1 :loop)
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       escapeInConstructorThatAlwaysThrowsObservesStoredValue) {
  // class Foo {
  //   final int count;
  //   Foo() {
  //     count = 2;
  //     Registry.saved = this;
  //     ((String) null).length();  // always throws
  //   }
  // }
  // class Bar {
  //   final int seen;
  //   Bar() { seen = Registry.saved.count; }  // reads 2
  // }
  // Constant propagation finds no way out of Foo's constructor, but the saved
  // object is readable with `count` at 2.
  std::vector<DexClass*> classes;
  create_registry(&classes);
  add_count_field();
  add_constructor_that_always_throws();
  classes.push_back(m_cc->create());
  ClassCreator bar_cc(DexType::make_type("LBar;"));
  bar_cc.set_super(type::java_lang_Object());
  bar_cc.add_field(DexField::make_field("LBar;.seen:I")
                       ->make_concrete(ACC_PUBLIC | ACC_FINAL));
  auto* bar_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LBar;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (sget-object "LRegistry;.saved:LFoo;")
       (move-result-pseudo-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v1)
       (iput v1 v0 "LBar;.seen:I")
       (return-void)))
  )");
  bar_cc.add_method(bar_ctor);
  auto* bar_reader = assembler::method_from_string(R"(
    (method (public static) "LBar;.getSeen:(LBar;)I"
      ((load-param-object v0)
       (iget v0 "LBar;.seen:I")
       (move-result-pseudo v0)
       (return v0)))
  )");
  bar_cc.add_method(bar_reader);
  classes.push_back(bar_cc.create());
  const auto original_ctor = assembler::to_s_expr(bar_ctor->get_code());
  const auto original_reader = assembler::to_s_expr(bar_reader->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(bar_ctor->get_code()), original_ctor);
  EXPECT_EQ(assembler::to_s_expr(bar_reader->get_code()), original_reader);
}

TEST_F(FinalInlineTest,
       escapeInConstructorThatAlwaysThrowsRecordsNoFieldValues) {
  // Foo stores 2 in `count` and saves `this` in Registry.saved before its
  // constructor throws, so other code can still read `count` as 2. In
  // escapeInConstructorThatAlwaysThrowsObservesStoredValue, Bar reads `count`
  // through Registry.saved, and that test checks that the read stays. It
  // passes whether `count` is Top (unknown) or Bottom (no possible value),
  // because neither supplies a constant. So this test asks get_field_value
  // directly. It must return Top: Bottom would claim that no read of `count`
  // sees any value.
  std::vector<DexClass*> classes;
  create_registry(&classes);
  add_count_field();
  add_constructor_that_always_throws();
  classes.push_back(m_cc->create());
  walk::code(classes, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      classes, /* create_init_class_insns */ false);
  auto method_override_graph = method_override_graph::build_graph(classes);
  const auto method_handle_pins = method::gather_method_handle_pins(classes);
  const auto constructor_only_ifields =
      constant_propagation::gather_constructor_only_ifields(
          classes, local_pointers::analyze_constructors(classes, {}),
          method_handle_pins);
  size_t possible_cycles = 0;
  const auto wps = final_inline::analyze_and_simplify_inits(
      classes, init_classes_with_side_effects, /* xstores */ nullptr,
      /* blocklist_types */ {},
      constant_propagation::gather_inferable_ifields(
          classes, constructor_only_ifields, {}, *method_override_graph),
      constructor_only_ifields, constant_propagation::NullCheckMethods(),
      possible_cycles);
  walk::code(classes, [](DexMethod*, IRCode& code) { code.clear_cfg(); });

  EXPECT_TRUE(
      wps.get_field_value(DexField::get_field("LFoo;.count:I")->as_def())
          .is_top());
}

// Creates `class Sink { static Object last; }`.
static DexClass* create_sink() {
  auto* cc_type = DexType::make_type("LSink;");
  ClassCreator cc(cc_type);
  cc.set_super(type::java_lang_Object());
  auto* last_ref = DexField::make_field("LSink;.last:Ljava/lang/Object;");
  auto* last = last_ref->make_concrete(ACC_PUBLIC | ACC_STATIC);
  cc.add_field(last);
  return cc.create();
}

TEST_F(FinalInlineTest, storeOfGetterResultOtherThanThisAllowsInference) {
  // class Foo {
  //   final int count;
  //   final Object name;
  //   Foo(Object n) {
  //     name = n;
  //     Sink.last = getName();  // the name, never the object
  //     count = 7;
  //   }
  //   Object getName() { return name; }
  // }
  // Nothing saves the object, so no code can read count before it is set,
  // and getCount() reads 7.
  std::vector<DexClass*> classes;
  classes.push_back(create_sink());
  add_count_field();
  add_name_field_and_getter();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput-object v1 v0 "LFoo;.name:Ljava/lang/Object;")
       (invoke-virtual (v0) "LFoo;.getName:()Ljava/lang/Object;")
       (move-result-object v2)
       (sput-object v2 "LSink;.last:Ljava/lang/Object;")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  classes.push_back(m_cc->create());

  run(classes, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, storeOfObjectReturnedThroughNestedCallBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { Registry.saved = outer(this); Registry.observe(); count = 7; }
  //   static Foo outer(Foo foo) { return Registry.same(foo); }
  // }
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.outer:(LFoo;)LFoo;")
       (move-result-object v1)
       (sput-object v1 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_outer = assembler::method_from_string(R"(
    (method (public static) "LFoo;.outer:(LFoo;)LFoo;"
      ((load-param-object v0)
       (invoke-static (v0) "LRegistry;.same:(LFoo;)LFoo;")
       (move-result-object v0)
       (return-object v0)))
  )");
  m_cc->add_method(foo_outer);
  auto* foo_cls = m_cc->create();
  classes.push_back(foo_cls);
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, storeOfObjectReturnedByOverrideBlocksInference) {
  // class Base { Foo pick(Foo foo) { return null; } }
  // class Echo extends Base { Foo pick(Foo foo) { return foo; } }
  // class Foo {
  //   final int count;
  //   Foo(Base base) {
  //     Registry.saved = base.pick(this);  // the object when base is an Echo
  //     Registry.observe();
  //     count = 7;
  //   }
  // }
  // The receiver is not the object, so the call may run any override of
  // Base.pick, even one outside Foo's hierarchy; Echo's returns the object.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  auto* base_type = DexType::make_type("LBase;");
  ClassCreator base_cc(base_type);
  base_cc.set_super(type::java_lang_Object());
  auto* base_pick = assembler::method_from_string(R"(
    (method (public) "LBase;.pick:(LFoo;)LFoo;"
      ((load-param-object v0)
       (load-param-object v1)
       (const v0 0)
       (return-object v0)))
  )");
  base_cc.add_method(base_pick);
  auto* base_cls = base_cc.create();
  classes.push_back(base_cls);
  auto* echo_type = DexType::make_type("LEcho;");
  ClassCreator echo_cc(echo_type);
  auto* base_type2 = DexType::make_type("LBase;");
  echo_cc.set_super(base_type2);
  auto* echo_pick = assembler::method_from_string(R"(
    (method (public) "LEcho;.pick:(LFoo;)LFoo;"
      ((load-param-object v0)
       (load-param-object v1)
       (return-object v1)))
  )");
  echo_cc.add_method(echo_pick);
  auto* echo_cls = echo_cc.create();
  classes.push_back(echo_cls);
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LBase;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-virtual (v1 v0) "LBase;.pick:(LFoo;)LFoo;")
       (move-result-object v2)
       (sput-object v2 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_cls = m_cc->create();
  classes.push_back(foo_cls);
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       storeOfObjectReturnedThroughMutualRecursionBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() {
  //     b(this, 1);
  //     Registry.saved = a(this, 1);
  //     Registry.observe();
  //     count = 7;
  //   }
  //   static Foo a(Foo foo, int n) { return b(foo, n - 1); }
  //   static Foo b(Foo foo, int n) { return n == 0 ? foo : a(foo, n); }
  // }
  // The constructor asks about b first. Summarizing b summarizes a, which
  // reads b's unfinished summary, still false. A later round must make a's
  // summary true, or Redex misses that storing a's result saves the object.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 1)
       (invoke-static (v0 v1) "LFoo;.b:(LFoo;I)LFoo;")
       (invoke-static (v0 v1) "LFoo;.a:(LFoo;I)LFoo;")
       (move-result-object v2)
       (sput-object v2 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_a = assembler::method_from_string(R"(
    (method (public static) "LFoo;.a:(LFoo;I)LFoo;"
      ((load-param-object v0)
       (load-param v1)
       (add-int/lit v1 v1 -1)
       (invoke-static (v0 v1) "LFoo;.b:(LFoo;I)LFoo;")
       (move-result-object v0)
       (return-object v0)))
  )");
  m_cc->add_method(foo_a);
  auto* foo_b = assembler::method_from_string(R"(
    (method (public static) "LFoo;.b:(LFoo;I)LFoo;"
      ((load-param-object v0)
       (load-param v1)
       (if-nez v1 :recurse)
       (return-object v0)
       (:recurse)
       (invoke-static (v0 v1) "LFoo;.a:(LFoo;I)LFoo;")
       (move-result-object v0)
       (return-object v0)))
  )");
  m_cc->add_method(foo_b);
  auto* foo_cls = m_cc->create();
  classes.push_back(foo_cls);
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       objectNotReturnedThroughMutualRecursionAllowsInference) {
  // class Foo {
  //   final int count;
  //   Foo() {
  //     a(this, 1);
  //     Sink.last = b(this, 1);
  //     count = 7;
  //   }
  //   static Foo a(Foo foo, int n) { return b(foo, n); }
  //   static Foo b(Foo foo, int n) { return n > 0 ? a(foo, n - 1) : null; }
  // }
  // Each method returns the other's result or null, never the object, so
  // storing b's result lets no code read count. Reaching a first makes b read
  // a's unfinished summary; both answers must still come out false, as they
  // do when b is reached first.
  std::vector<DexClass*> classes;
  classes.push_back(create_sink());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 1)
       (invoke-static (v0 v1) "LFoo;.a:(LFoo;I)LFoo;")
       (invoke-static (v0 v1) "LFoo;.b:(LFoo;I)LFoo;")
       (move-result-object v2)
       (sput-object v2 "LSink;.last:Ljava/lang/Object;")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_a = assembler::method_from_string(R"(
    (method (public static) "LFoo;.a:(LFoo;I)LFoo;"
      ((load-param-object v0)
       (load-param v1)
       (invoke-static (v0 v1) "LFoo;.b:(LFoo;I)LFoo;")
       (move-result-object v0)
       (return-object v0)))
  )");
  m_cc->add_method(foo_a);
  auto* foo_b = assembler::method_from_string(R"(
    (method (public static) "LFoo;.b:(LFoo;I)LFoo;"
      ((load-param-object v0)
       (load-param v1)
       (if-lez v1 :done)
       (add-int/lit v1 v1 -1)
       (invoke-static (v0 v1) "LFoo;.a:(LFoo;I)LFoo;")
       (move-result-object v0)
       (return-object v0)
       (:done)
       (const v2 0)
       (return-object v2)))
  )");
  m_cc->add_method(foo_b);
  auto* reader = add_count_reader();
  classes.push_back(m_cc->create());

  run(classes, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, storeOfSummaryLeftOutOfLastRoundBlocksInference) {
  // class Base { Foo pick(Foo foo) { return Foo.a(foo, this); } }
  // class Echo extends Base { Foo pick(Foo foo) { return Foo.a(foo, null); } }
  // class Foo {
  //   final int count;
  //   Foo(Base base, Echo echo) {
  //     a(this, base);
  //     Registry.saved = echo.pick(this);
  //     Registry.observe();
  //     count = 7;
  //   }
  //   static Foo a(Foo foo, Base base) {
  //     return base == null ? foo : base.pick(foo);
  //   }
  // }
  // `new Foo(null, new Echo())` stores the unfinished Foo in Registry.saved:
  // echo.pick(this) returns a(this, null), which is the Foo itself, so
  // observe() reads count while it is 0.
  // Solving a's summary takes rounds: the first one summarizes Base.pick and
  // Echo.pick as false, reading a's unfinished summary, and then finds that
  // a returns foo. The next round makes Base.pick true, so it no longer asks
  // about Echo.pick, the other method that a's call may run. Echo.pick's
  // summary of false from the first round is out of date and must not be
  // kept: Echo.pick returns a's result, which may be the object.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  ClassCreator base_cc(DexType::make_type("LBase;"));
  base_cc.set_super(type::java_lang_Object());
  base_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LBase;.pick:(LFoo;)LFoo;"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-static (v1 v0) "LFoo;.a:(LFoo;LBase;)LFoo;")
       (move-result-object v1)
       (return-object v1)))
  )"));
  classes.push_back(base_cc.create());
  ClassCreator echo_cc(DexType::make_type("LEcho;"));
  echo_cc.set_super(DexType::make_type("LBase;"));
  echo_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LEcho;.pick:(LFoo;)LFoo;"
      ((load-param-object v0)
       (load-param-object v1)
       (const v2 0)
       (invoke-static (v1 v2) "LFoo;.a:(LFoo;LBase;)LFoo;")
       (move-result-object v1)
       (return-object v1)))
  )"));
  classes.push_back(echo_cc.create());
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LBase;LEcho;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param-object v2)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0 v1) "LFoo;.a:(LFoo;LBase;)LFoo;")
       (invoke-virtual (v2 v0) "LEcho;.pick:(LFoo;)LFoo;")
       (move-result-object v3)
       (sput-object v3 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v4 7)
       (iput v4 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.a:(LFoo;LBase;)LFoo;"
      ((load-param-object v0)
       (load-param-object v1)
       (if-eqz v1 :direct)
       (invoke-virtual (v1 v0) "LBase;.pick:(LFoo;)LFoo;")
       (move-result-object v0)
       (:direct)
       (return-object v0)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, storeOfGetterOverrideReturningThisBlocksInference) {
  // class Foo {
  //   final int count;
  //   final Object name;
  //   Foo(Object n) {
  //     name = n;
  //     Registry.saved = (Foo) getName();  // the object when it is a SubFoo
  //     Registry.observe();
  //     count = 7;
  //   }
  //   Object getName() { return name; }
  // }
  // class SubFoo extends Foo {
  //   SubFoo() { super(null); }
  //   Object getName() { return this; }
  // }
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  add_name_field_and_getter();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput-object v1 v0 "LFoo;.name:Ljava/lang/Object;")
       (invoke-virtual (v0) "LFoo;.getName:()Ljava/lang/Object;")
       (move-result-object v2)
       (check-cast v2 "LFoo;")
       (move-result-pseudo-object v2)
       (sput-object v2 "LRegistry;.saved:LFoo;")
       (invoke-static () "LRegistry;.observe:()V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  ClassCreator sub_cc(DexType::make_type("LSubFoo;"));
  sub_cc.set_super(DexType::make_type("LFoo;"));
  sub_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LSubFoo;.<init>:()V"
      ((load-param-object v0)
       (const v1 0)
       (invoke-direct (v0 v1) "LFoo;.<init>:(Ljava/lang/Object;)V")
       (return-void)))
  )"));
  sub_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LSubFoo;.getName:()Ljava/lang/Object;"
      ((load-param-object v0)
       (return-object v0)))
  )"));
  classes.push_back(sub_cc.create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       getterOfFieldSetByExternalConstructorAfterItBlocksInference) {
  // public class LibBase {  // external
  //   protected Object slot;
  //   protected LibBase() { slot = this; }
  // }
  // final class Foo extends LibBase {
  //   static int seen;
  //   final int value;
  //   Foo() { super(); seen = inspect((Foo) inherited()); value = 7; }
  //   private Object inherited() { return slot; }
  //   private static int inspect(Foo f) { return f.value; }
  // }
  // LibBase() stores the object in slot without running app code. inherited()
  // then returns it, loaded from slot, although its summary is false: it
  // returns no parameter. The fold stays off because LibBase is an external
  // class: every field counts as read from the call of LibBase() on, before
  // value = 7.
  auto* lib_type = DexType::make_type("LLibBase;");
  ClassCreator lib_cc(lib_type);
  lib_cc.set_super(type::java_lang_Object());
  lib_cc.set_external();
  add_external_method(&lib_cc, "LLibBase;.<init>:()V",
                      ACC_PROTECTED | ACC_CONSTRUCTOR, /* is_virtual */ false);
  auto* slot_ref = DexField::make_field("LLibBase;.slot:Ljava/lang/Object;");
  auto* slot = dynamic_cast<DexField*>(slot_ref);
  slot->set_access(ACC_PROTECTED);
  slot->set_external();
  lib_cc.add_field(slot);
  auto* lib = lib_cc.create();

  m_cc->set_super(lib->get_type());
  m_cc->set_access(ACC_PUBLIC | ACC_FINAL);
  add_instance_field("LFoo;.value:I", ACC_PUBLIC | ACC_FINAL);
  auto* seen_ref = DexField::make_field("LFoo;.seen:I");
  auto* seen_field = seen_ref->make_concrete(ACC_STATIC);
  m_cc->add_field(seen_field);
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LLibBase;.<init>:()V")
       (invoke-direct (v0) "LFoo;.inherited:()Ljava/lang/Object;")
       (move-result-object v1)
       (check-cast v1 "LFoo;")
       (move-result-pseudo-object v1)
       (invoke-static (v1) "LFoo;.inspect:(LFoo;)I")
       (move-result v1)
       (sput v1 "LFoo;.seen:I")
       (const v1 7)
       (iput v1 v0 "LFoo;.value:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_inherited = assembler::method_from_string(R"(
    (method (private) "LFoo;.inherited:()Ljava/lang/Object;"
      ((load-param-object v0)
       (iget-object v0 "LLibBase;.slot:Ljava/lang/Object;")
       (move-result-pseudo-object v0)
       (return-object v0)))
  )");
  m_cc->add_method(foo_inherited);
  auto* inspect = assembler::method_from_string(R"(
    (method (private static) "LFoo;.inspect:(LFoo;)I"
      ((load-param-object v0)
       (iget v0 "LFoo;.value:I")
       (move-result-pseudo v0)
       (return v0)))
  )");
  m_cc->add_method(inspect);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(inspect->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(inspect->get_code()), original);
}

TEST_F(FinalInlineTest, followedMethodStoringGetterResultAllowsInference) {
  // class Foo {
  //   final int count;
  //   final Object name;
  //   Foo(Object n) { name = n; init(); count = 7; }
  //   private void init() { Sink.last = getName(); }  // never the object
  //   Object getName() { return name; }
  // }
  // init() saves the name, not the object, so getCount() reads 7.
  std::vector<DexClass*> classes;
  classes.push_back(create_sink());
  add_count_field();
  add_name_field_and_getter();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput-object v1 v0 "LFoo;.name:Ljava/lang/Object;")
       (invoke-direct (v0) "LFoo;.init:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_init = assembler::method_from_string(R"(
    (method (private) "LFoo;.init:()V"
      ((load-param-object v0)
       (invoke-virtual (v0) "LFoo;.getName:()Ljava/lang/Object;")
       (move-result-object v1)
       (sput-object v1 "LSink;.last:Ljava/lang/Object;")
       (return-void)))
  )");
  m_cc->add_method(foo_init);
  auto* reader = add_count_reader();
  classes.push_back(m_cc->create());

  run(classes, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, followedMethodStoringReturnedObjectBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { init(); Registry.observe(); count = 7; }
  //   private void init() { Registry.saved = Registry.same(this); }
  // }
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-direct (v0) "LFoo;.init:()V")
       (invoke-static () "LRegistry;.observe:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_init = assembler::method_from_string(R"(
    (method (private) "LFoo;.init:()V"
      ((load-param-object v0)
       (invoke-static (v0) "LRegistry;.same:(LFoo;)LFoo;")
       (move-result-object v1)
       (sput-object v1 "LRegistry;.saved:LFoo;")
       (return-void)))
  )");
  m_cc->add_method(foo_init);
  auto* foo_cls = m_cc->create();
  classes.push_back(foo_cls);
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, callOnGetterResultOtherThanThisAllowsInference) {
  // class Helper {
  //   static int seen;
  //   static void inspect(Object o) { if (o != null) seen = ((Foo) o).count; }
  // }
  // class Foo {
  //   final int count;
  //   final Object name;
  //   Foo(Object n) { name = n; Helper.inspect(getName()); count = 7; }
  //   Object getName() { return name; }
  // }
  // getName() never returns the object, so inspect() reads count of the Foo
  // passed in, built before: `new Foo(new Foo(null))` sets seen to 7.
  std::vector<DexClass*> classes;
  auto* helper_type = DexType::make_type("LHelper;");
  ClassCreator helper_cc(helper_type);
  helper_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LHelper;.seen:I", &helper_cc);
  auto* inspect = assembler::method_from_string(R"(
    (method (public static) "LHelper;.inspect:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (if-eqz v0 :done)
       (check-cast v0 "LFoo;")
       (move-result-pseudo-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LHelper;.seen:I")
       (:done)
       (return-void)))
  )");
  helper_cc.add_method(inspect);
  auto* helper_cls = helper_cc.create();
  classes.push_back(helper_cls);
  add_count_field();
  add_name_field_and_getter();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput-object v1 v0 "LFoo;.name:Ljava/lang/Object;")
       (invoke-virtual (v0) "LFoo;.getName:()Ljava/lang/Object;")
       (move-result-object v2)
       (invoke-static (v2) "LHelper;.inspect:(Ljava/lang/Object;)V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_cls = m_cc->create();
  classes.push_back(foo_cls);

  run(classes, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (if-eqz v0 :done)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v0)
      (const v1 7)
      (sput v1 "LHelper;.seen:I")
      (:done)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(inspect->get_code(), expected.get());
}

TEST_F(FinalInlineTest, superclassConstructorCallOnOtherObjectAllowsInference) {
  // class OtherBase {
  //   static Object other;
  //   OtherBase() { other.hashCode(); }  // never sees the Foo being built
  // }
  // class Foo extends OtherBase {
  //   final int count;
  //   Foo() { super(); count = 7; }
  // }
  // Every read of count sees 7.
  ClassCreator base_cc(DexType::make_type("LOtherBase;"));
  base_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LOtherBase;.other:Ljava/lang/Object;",
                               &base_cc);
  base_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LOtherBase;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (sget-object "LOtherBase;.other:Ljava/lang/Object;")
       (move-result-pseudo-object v1)
       (invoke-virtual (v1) "Ljava/lang/Object;.hashCode:()I")
       (return-void)))
  )"));
  auto* base = base_cc.create();
  m_cc->set_super(base->get_type());
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LOtherBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({base, cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

namespace {

// Creates `Callback` and `ChainBase`:
//   interface Callback {}
//   abstract class ChainBase implements Callback {
//     Callback next;
//     ChainBase(Callback next) { this.next = next; }
//   }
DexClass* create_chain_base(std::vector<DexClass*>* classes) {
  ClassCreator callback_cc(DexType::make_type("LCallback;"));
  callback_cc.set_super(type::java_lang_Object());
  callback_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* callback = callback_cc.create();
  classes->push_back(callback);
  ClassCreator base_cc(DexType::make_type("LChainBase;"));
  base_cc.set_super(type::java_lang_Object());
  base_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  base_cc.add_interface(callback->get_type());
  base_cc.add_field(DexField::make_field("LChainBase;.next:LCallback;")
                        ->make_concrete(ACC_PUBLIC));
  base_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LChainBase;.<init>:(LCallback;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput-object v1 v0 "LChainBase;.next:LCallback;")
       (return-void)))
  )"));
  auto* base = base_cc.create();
  classes->push_back(base);
  return base;
}

} // namespace

TEST_F(FinalInlineTest,
       superclassConstructorStoringOtherArgumentAllowsInference) {
  // class Foo extends ChainBase {
  //   final int count;
  //   Foo(Callback next) { super(next); count = 7; }
  // }
  // ChainBase() stores its argument, which may have the object's type but is
  // never the object, so every read of count sees 7.
  std::vector<DexClass*> classes;
  auto* base = create_chain_base(&classes);
  m_cc->set_super(base->get_type());
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LCallback;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0 v1) "LChainBase;.<init>:(LCallback;)V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  classes.push_back(m_cc->create());

  run(classes, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, objectPassedInUnstoredPositionAllowsInference) {
  // class Foo extends ChainBase {
  //   final int count;
  //   Foo(Callback next) {
  //     super(next);
  //     Linker.link(this, Linker.other);  // stores Linker.other, not the Foo
  //     Linker.observe();
  //     count = 7;
  //   }
  // }
  std::vector<DexClass*> classes;
  auto* base = create_chain_base(&classes);
  create_linker(&classes);
  m_cc->set_super(base->get_type());
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LCallback;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0 v1) "LChainBase;.<init>:(LCallback;)V")
       (sget-object "LLinker;.other:LCallback;")
       (move-result-pseudo-object v2)
       (invoke-static (v0 v2) "LLinker;.link:(LCallback;LCallback;)V")
       (invoke-static () "LLinker;.observe:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  classes.push_back(m_cc->create());

  run(classes, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, objectPassedInStoredPositionLaterBlocksInference) {
  // Like objectPassedInUnstoredPositionAllowsInference, but the constructor
  // then also calls Linker.link(Linker.other, this), which stores the Foo, and
  // observe() reads count through it while it is still 0.
  std::vector<DexClass*> classes;
  auto* base = create_chain_base(&classes);
  auto* observe = create_linker(&classes);
  m_cc->set_super(base->get_type());
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LCallback;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0 v1) "LChainBase;.<init>:(LCallback;)V")
       (sget-object "LLinker;.other:LCallback;")
       (move-result-pseudo-object v2)
       (invoke-static (v0 v2) "LLinker;.link:(LCallback;LCallback;)V")
       (invoke-static (v2 v0) "LLinker;.link:(LCallback;LCallback;)V")
       (invoke-static () "LLinker;.observe:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, objectAfterWideArgumentStoredBlocksInference) {
  // Like objectPassedInStoredPositionLaterBlocksInference, but the object
  // follows a long argument: WideLinker.store(1L, this) stores it.
  std::vector<DexClass*> classes;
  auto* observe = create_linker(&classes);
  ClassCreator store_cc(DexType::make_type("LWideLinker;"));
  store_cc.set_super(type::java_lang_Object());
  store_cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LWideLinker;.store:(JLCallback;)V"
      ((load-param-wide v0)
       (load-param-object v2)
       (sput-object v2 "LLinker;.saved:LCallback;")
       (return-void)))
  )"));
  classes.push_back(store_cc.create());
  auto* base = create_chain_base(&classes);
  m_cc->set_super(base->get_type());
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LCallback;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0 v1) "LChainBase;.<init>:(LCallback;)V")
       (const-wide v2 1)
       (invoke-static (v2 v0) "LWideLinker;.store:(JLCallback;)V")
       (invoke-static () "LLinker;.observe:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       laterCallReadsReferenceSavedByAllowlistedMethodBlocksInference) {
  // class Foo {
  //   final int count;
  //   Foo() { helper(this); count = 7; }
  //   static void helper(Foo foo) {
  //     save(foo);
  //     Registry.observe();  // observe() sees 0
  //   }
  //   static void save(Foo foo) { Registry.saved = foo; }
  // }
  // The config allowlists save, which exempts only its own field reads.
  std::vector<DexClass*> classes;
  auto* observe = create_registry(&classes);
  add_count_field();
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.helper:(LFoo;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.helper:(LFoo;)V"
      ((load-param-object v0)
       (invoke-static (v0) "LFoo;.save:(LFoo;)V")
       (invoke-static () "LRegistry;.observe:()V")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.save:(LFoo;)V"
      ((load-param-object v0)
       (sput-object v0 "LRegistry;.saved:LFoo;")
       (return-void)))
  )"));
  classes.push_back(m_cc->create());
  const auto original = assembler::to_s_expr(observe->get_code());

  run(classes, /* xstores */ nullptr, /* create_init_class_insns */ false,
      {"save"});

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, sameCallWithObjectInOtherParameterBlocksInference) {
  // class Base { void take(Object a, Object b) {} }
  // class Impl extends Base {
  //   void take(Object a, Object b) {
  //     if (a != null) Foo.getCount((Foo) a);
  //   }
  // }
  // class Foo {
  //   static Base sink;
  //   final int count;
  //   Foo() { sink.take(null, this); sink.take(this, null); count = 7; }
  //   static int getCount(Foo foo) { return foo.count; }  // 0
  // }
  // When sink is an Impl, the first call passes the object to Impl.take() in
  // b. After each call that Foo() makes, record() clears the list of methods
  // the check has visited, so the check visits Impl.take() afresh for the
  // second call, with the object in a. There it finds that Impl.take() can
  // call getCount() while count is 0.
  ClassCreator base_cc(DexType::make_type("LBase;"));
  base_cc.set_super(type::java_lang_Object());
  base_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LBase;.take:(Ljava/lang/Object;Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param-object v2)
       (return-void)))
  )"));
  auto* base = base_cc.create();

  ClassCreator impl_cc(DexType::make_type("LImpl;"));
  impl_cc.set_super(base->get_type());
  impl_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LImpl;.take:(Ljava/lang/Object;Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param-object v2)
       (if-eqz v1 :skip)
       (check-cast v1 "LFoo;")
       (move-result-pseudo-object v1)
       (invoke-static (v1) "LFoo;.getCount:(LFoo;)I")
       (:skip)
       (return-void)))
  )"));
  auto* impl = impl_cc.create();

  add_count_field();
  create_field_with_zero_value("LFoo;.sink:LBase;", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (sget-object "LFoo;.sink:LBase;")
       (move-result-pseudo-object v1)
       (const v2 0)
       (invoke-virtual (v1 v2 v0) "LBase;.take:(Ljava/lang/Object;Ljava/lang/Object;)V")
       (invoke-virtual (v1 v0 v2) "LBase;.take:(Ljava/lang/Object;Ljava/lang/Object;)V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({base, impl, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, inheritedMethodCalledOnOtherObjectAllowsInference) {
  // class Base { void describe() {} }
  // class Other extends Base {}
  // class Foo extends Base {
  //   final int count;
  //   Foo(Other other) { helper(this, other); count = 7; }
  //   static void helper(Foo foo, Other other) { other.describe(); }
  //   void describe() { observed = count; }
  // }
  // other.describe() resolves to Base.describe(), which Foo overrides, but
  // the call is never handed the Foo being built, so every read of count
  // sees 7.
  ClassCreator base_cc(DexType::make_type("LBase;"));
  base_cc.set_super(type::java_lang_Object());
  base_cc.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LBase;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (return-void)))
  )"));
  base_cc.add_method(assembler::method_from_string(R"(
    (method (public) "LBase;.describe:()V"
      ((load-param-object v0) (return-void)))
  )"));
  auto* base = base_cc.create();
  ClassCreator other_cc(DexType::make_type("LOther;"));
  other_cc.set_super(base->get_type());
  auto* other = other_cc.create();
  m_cc->set_super(base->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LOther;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "LBase;.<init>:()V")
       (invoke-static (v0 v1) "LFoo;.helper:(LFoo;LOther;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.helper:(LFoo;LOther;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-virtual (v1) "LOther;.describe:()V")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public) "LFoo;.describe:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({base, other, cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, otherObjectPassedAsInterfaceAllowsInference) {
  // interface Marker {}
  // class Foo {
  //   static Marker saved;
  //   final int count;
  //   Foo(Marker marker) { save(this, marker); count = 7; }
  //   static void save(Foo foo, Marker marker) { saved = marker; }
  // }
  // save() stores its Marker parameter. The verifier would accept a Foo for
  // that parameter, although Foo does not implement Marker. Here it holds
  // another object.
  ClassCreator marker_cc(DexType::make_type("LMarker;"));
  marker_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  marker_cc.set_super(type::java_lang_Object());
  auto* marker = marker_cc.create();
  add_count_field();
  create_field_with_zero_value("LFoo;.saved:LMarker;", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LMarker;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0 v1) "LFoo;.save:(LFoo;LMarker;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.save:(LFoo;LMarker;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (sput-object v1 "LFoo;.saved:LMarker;")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({marker, cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, otherObjectOfMissingTypeAllowsInference) {
  // class Foo {
  //   static Missing saved;  // Missing has no definition in the input
  //   final int count;
  //   Foo(Missing missing) { save(this, missing); count = 7; }
  //   static void save(Foo foo, Missing missing) { saved = missing; }
  // }
  // save() stores its Missing parameter, which may be an interface that
  // accepts a Foo. Here it holds another object.
  add_count_field();
  create_field_with_zero_value("LFoo;.saved:LMissing;", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LMissing;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0 v1) "LFoo;.save:(LFoo;LMissing;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.save:(LFoo;LMissing;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (sput-object v1 "LFoo;.saved:LMissing;")
       (return-void)))
  )"));
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

namespace {

// Creates `AbstractBase`, whose constructor calls the abstract `hook()`:
//   abstract class AbstractBase {
//     AbstractBase() { hook(); }
//     public abstract void hook();
//   }
DexClass* create_abstract_base_calling_hook() {
  auto* base_type = DexType::make_type("LAbstractBase;");
  ClassCreator base_cc(base_type);
  base_cc.set_super(type::java_lang_Object());
  base_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  auto* abstract_base_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LAbstractBase;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-virtual (v0) "LAbstractBase;.hook:()V")
       (return-void)))
  )");
  base_cc.add_method(abstract_base_ctor);
  auto* abstract_hook_ref = DexMethod::make_method("LAbstractBase;.hook:()V");
  auto* abstract_hook = dynamic_cast<DexMethod*>(abstract_hook_ref);
  abstract_hook->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                               /* is_virtual */ true);
  base_cc.add_method(abstract_hook);
  return base_cc.create();
}

} // namespace

TEST_F(FinalInlineTest, abstractSuperclassConstructorCallbackAllowsInference) {
  // class Foo extends AbstractBase {
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public void hook() { observed = 1; }  // does not read count
  // }
  // Every read of count sees 7.
  auto* base = create_abstract_base_calling_hook();

  m_cc->set_super(base->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LAbstractBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_hook = assembler::method_from_string(R"(
    (method (public) "LFoo;.hook:()V"
      ((load-param-object v0)
       (const v1 1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(foo_hook);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({base, cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest,
       abstractCallbackExcludedFromOptimizationBlocksInference) {
  // As abstractSuperclassConstructorCallbackAllowsInference, but
  // AbstractBase.hook() is excluded from optimization (no_optimizations), as
  // for a class whose build-time code may differ from what runs: what runs
  // in its place is unknown, so the fold stays blocked.
  auto* base = create_abstract_base_calling_hook();
  auto* hook_ref = DexMethod::get_method("LAbstractBase;.hook:()V");
  auto* abstract_hook = hook_ref->as_def();
  abstract_hook->rstate.set_no_optimizations();

  m_cc->set_super(base->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LAbstractBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_hook = assembler::method_from_string(R"(
    (method (public) "LFoo;.hook:()V"
      ((load-param-object v0)
       (const v1 1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(foo_hook);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({base, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest,
       packagePrivateCallbackShadowedInOtherPackageBlocksInference) {
  // package p;
  // public abstract class Base {
  //   protected Base() { hook(); }
  //   abstract void hook();
  // }
  // public abstract class Impl extends Base {
  //   native void hook();
  // }
  //
  // (default package)
  // class Foo extends p.Impl {
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   void hook() {}  // package-private elsewhere: overrides nothing in p
  // }
  // Base() runs the native Impl.hook() on a Foo, which may read count while
  // it is still 0.
  auto* base_type = DexType::make_type("Lp/Base;");
  ClassCreator base_cc(base_type);
  base_cc.set_super(type::java_lang_Object());
  base_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  auto* base_ctor = assembler::method_from_string(R"(
    (method (protected constructor) "Lp/Base;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-virtual (v0) "Lp/Base;.hook:()V")
       (return-void)))
  )");
  base_cc.add_method(base_ctor);
  auto* base_hook_ref = DexMethod::make_method("Lp/Base;.hook:()V");
  auto* base_hook = base_hook_ref->make_concrete(ACC_ABSTRACT,
                                                 /* is_virtual */ true);
  base_cc.add_method(base_hook);
  auto* base = base_cc.create();

  auto* impl_type = DexType::make_type("Lp/Impl;");
  ClassCreator impl_cc(impl_type);
  impl_cc.set_super(base_type);
  impl_cc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  auto* impl_ctor = assembler::method_from_string(R"(
    (method (protected constructor) "Lp/Impl;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Lp/Base;.<init>:()V")
       (return-void)))
  )");
  impl_cc.add_method(impl_ctor);
  auto* impl_hook_ref = DexMethod::make_method("Lp/Impl;.hook:()V");
  auto* impl_hook = impl_hook_ref->make_concrete(ACC_NATIVE,
                                                 /* is_virtual */ true);
  impl_cc.add_method(impl_hook);
  auto* impl = impl_cc.create();

  m_cc->set_super(impl_type);
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Lp/Impl;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_hook = assembler::method_from_string(R"(
    (method () "LFoo;.hook:()V"
      ((return-void)))
  )");
  m_cc->add_method(foo_hook);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({base, impl, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, abstractSuperclassConstructorCallbackBlocksInference) {
  // Like abstractSuperclassConstructorCallbackAllowsInference, but Foo.hook()
  // reads count, which is still 0 when AbstractBase() calls it:
  //   public void hook() { observed = count; }
  auto* base = create_abstract_base_calling_hook();
  m_cc->set_super(base->get_type());
  add_count_field();
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LAbstractBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* hook = assembler::method_from_string(R"(
    (method (public) "LFoo;.hook:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(hook);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(hook->get_code());

  run({base, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(hook->get_code()), original);
}

TEST_F(FinalInlineTest, abstractCallbackOfRootClassAllowsInference) {
  // abstract class Foo extends AbstractBase {  // root
  //   final int count;
  //   Foo() { super(); count = 7; }
  // }
  // No non-abstract app class extends AbstractBase. Exercises L10: making
  // Foo a root does not let a class missing from the input extend it. So no
  // implementation of hook() can run, and every read of count sees 7.
  auto* base = create_abstract_base_calling_hook();

  m_cc->set_super(base->get_type());
  m_cc->set_access(ACC_PUBLIC | ACC_ABSTRACT);
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LAbstractBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  cls->rstate.set_root();

  run({base, cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, nativeImplementationOfAbstractCallbackBlocksInference) {
  // class Foo extends AbstractBase {
  //   final int count;
  //   Foo() { super(); count = 7; }
  //   public native void hook();  // JNI may read count: 0
  // }
  // The nearest declaration of hook() in Foo's class chain has no code that
  // the check can analyze.
  auto* base = create_abstract_base_calling_hook();
  m_cc->set_super(base->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LAbstractBase;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* hook_ref = DexMethod::make_method("LFoo;.hook:()V");
  auto* hook_method =
      hook_ref->make_concrete(ACC_PUBLIC | ACC_NATIVE, /* is_virtual */ true);
  m_cc->add_method(hook_method);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({base, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, objectStoredIntoItsOwnFieldAllowsInference) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // class Foo {
  //   final int count;
  //   Foo self;
  //   Foo() { self = this; count = 7; }
  //   static int getCount(Foo foo) { return foo.count; }
  // }
  // Code can read self only through the Foo, so the store does not let code
  // the check does not follow reach the Foo, and every read of count sees 7.
  add_count_field();
  add_instance_field("LFoo;.self:LFoo;");
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput-object v0 v0 "LFoo;.self:LFoo;")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v0 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

TEST_F(FinalInlineTest, objectStoredIntoItsOwnFieldKeepsReadByDefault) {
  //   class Foo {
  //     final int count;
  //     Foo self;
  //     Foo() { self = this; count = 7; }
  //     static int getCount(Foo foo) { return foo.count; }
  //   }
  // Without relaxed_constructor_this_escape_check, the check counts
  // `self = this` as an escape, so getCount() keeps its read of count.
  add_count_field();
  add_instance_field("LFoo;.self:LFoo;");
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput-object v0 v0 "LFoo;.self:LFoo;")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, objectStoredIntoItsOwnFieldIsObservedByDefault) {
  // Foo of objectStoredIntoItsOwnFieldAllowsInference, without getCount().
  // Without relaxed_constructor_this_escape_check, the check lists the
  // store `self = this` for count, and nothing else.
  add_count_field();
  add_instance_field("LFoo;.self:LFoo;");
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput-object v0 v0 "LFoo;.self:LFoo;")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(ctor);
  const Scope scope{m_cc->create()};
  const auto stores = find_insns(ctor, OPCODE_IPUT_OBJECT);

  auto observed_from = gather_observed_from(scope);

  EXPECT_EQ(observed_from[DexField::get_field("LFoo;.count:I")],
            std::set<const IRInstruction*>(stores.begin(), stores.end()));
}

TEST_F(FinalInlineTest, storeOfThisInUnreachableBlockIsNotRecorded) {
  // class Foo {
  //   final int count;
  //   Foo() { count = 7; }
  // }
  // An unreachable block in Foo() stores `this` into Registry.saved. Building
  // a CFG removes unreachable blocks, but a pass that edits a CFG can leave
  // one behind, so the test adds the block after building the CFG. The store
  // cannot run, so it cannot let other code read count, with either setting
  // of relaxed_constructor_this_escape_check.
  std::vector<DexClass*> classes;
  create_registry(&classes);
  add_count_field();
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(ctor);
  classes.push_back(m_cc->create());
  walk::code(classes, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  const auto candidates = constant_propagation::gather_constructor_only_ifields(
      classes, local_pointers::analyze_constructors(classes, {}),
      method::gather_method_handle_pins(classes));
  auto& cfg = ctor->get_code()->cfg();
  auto* unreachable = cfg.create_block();
  unreachable->push_back(
      (new IRInstruction(OPCODE_SPUT_OBJECT))
          ->set_src(0, 0)
          ->set_field(DexField::get_field("LRegistry;.saved:LFoo;")));
  unreachable->push_back(new IRInstruction(OPCODE_RETURN_VOID));
  const auto override_graph = method_override_graph::build_graph(classes);

  for (bool relaxed : {false, true}) {
    g_redex->relaxed_constructor_this_escape_check = relaxed;
    const auto inferable = constant_propagation::gather_inferable_ifields(
        classes, candidates, {}, *override_graph);
    EXPECT_EQ(inferable.observed_from.count(
                  DexField::get_field("LFoo;.count:I")->as_def()),
              0u)
        << "relaxed_constructor_this_escape_check = " << relaxed;
    EXPECT_TRUE(
        inferable.fields.count(DexField::get_field("LFoo;.count:I")->as_def()))
        << "relaxed_constructor_this_escape_check = " << relaxed;
  }
  walk::code(classes, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
}

// The class of the two tests below:
//   class Foo {
//     static Foo saved;
//     final int count;
//     Foo() { saved = peek(this); count = 7; }
//     static Foo peek(Foo f) { return f.missing; }
//   }
// Foo declares no field `missing`, so the load of `missing` does not
// resolve. Adds the two methods; the caller adds the fields.
DexMethod* add_peek_through_missing_field(ClassCreator* cc) {
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-static (v0) "LFoo;.peek:(LFoo;)LFoo;")
       (move-result-object v1)
       (sput-object v1 "LFoo;.saved:LFoo;")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  cc->add_method(ctor);
  cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.peek:(LFoo;)LFoo;"
      ((load-param-object v0)
       (iget-object v0 "LFoo;.missing:LFoo;")
       (move-result-pseudo-object v1)
       (return-object v1)))
  )"));
  return ctor;
}

TEST_F(FinalInlineTest, unresolvedLoadMakesStaticStoreAnEscape) {
  // With relaxed_constructor_this_escape_check, the check follows the Foo
  // through loads of its fields. The load of `missing` does not resolve, so the
  // check cannot rule out that it reads a field that holds the Foo. It
  // therefore treats the result of peek() as possibly the Foo and counts
  // `saved = peek(this)` as an escape.
  g_redex->relaxed_constructor_this_escape_check = true;
  add_count_field();
  create_field_with_zero_value("LFoo;.saved:LFoo;", m_cc.get());
  auto* ctor = add_peek_through_missing_field(m_cc.get());
  const Scope scope{m_cc->create()};
  const auto escapes = find_insns(ctor, OPCODE_SPUT_OBJECT);

  auto observed_from = gather_observed_from(scope);

  EXPECT_EQ(observed_from[DexField::get_field("LFoo;.count:I")],
            std::set<const IRInstruction*>(escapes.begin(), escapes.end()));
}

TEST_F(FinalInlineTest, unresolvedLoadDoesNotMakeStaticStoreAnEscapeByDefault) {
  // Without relaxed_constructor_this_escape_check, the check counts every store
  // of the Foo into a field as an escape, so it does not follow the Foo through
  // fields and does not treat the result of peek() as the Foo. It records no
  // escape at `saved = peek(this)`, and nothing is listed for count.
  add_count_field();
  create_field_with_zero_value("LFoo;.saved:LFoo;", m_cc.get());
  add_peek_through_missing_field(m_cc.get());
  const Scope scope{m_cc->create()};

  auto observed_from = gather_observed_from(scope);

  EXPECT_FALSE(observed_from.count(DexField::get_field("LFoo;.count:I")));
}

TEST_F(FinalInlineTest, objectReadBackBeforeItsStoreInLoopBlocksInference) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // class Foo {
  //   final int count;
  //   Foo self;
  //   Foo() {
  //     for (int i = 0; i < 2; i++) {
  //       if (self != null) self.observe();  // reads count while it is 0
  //       self = this;
  //     }
  //     count = 7;
  //   }
  //   void observe() { observed = count; }
  // }
  // The load of self comes before the store that puts the Foo there in the
  // code, but runs after it in the loop's second iteration.
  add_count_field();
  add_instance_field("LFoo;.self:LFoo;");
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (const v3 0)
       (const v4 2)
       (:loop)
       (if-ge v3 v4 :done)
       (iget-object v0 "LFoo;.self:LFoo;")
       (move-result-pseudo-object v1)
       (if-eqz v1 :store)
       (invoke-virtual (v1) "LFoo;.observe:()V")
       (:store)
       (iput-object v0 v0 "LFoo;.self:LFoo;")
       (add-int/lit v3 v3 1)
       (goto :loop)
       (:done)
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* observe = assembler::method_from_string(R"(
    (method (public) "LFoo;.observe:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(observe);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, objectReturnedFromItsOwnFieldBlocksInference) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // class Foo {
  //   final int count;
  //   Foo self;
  //   Foo() { self = this; self().observe(); count = 7; }
  //   private Foo self() { return self; }
  //   void observe() { observed = count; }  // reads count while it is 0
  // }
  // self() returns the Foo, which it loads from the field self.
  add_count_field();
  add_instance_field("LFoo;.self:LFoo;");
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iput-object v0 v0 "LFoo;.self:LFoo;")
       (invoke-direct (v0) "LFoo;.self:()LFoo;")
       (move-result-object v1)
       (invoke-virtual (v1) "LFoo;.observe:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_self = assembler::method_from_string(R"(
    (method (private) "LFoo;.self:()LFoo;"
      ((load-param-object v0)
       (iget-object v0 "LFoo;.self:LFoo;")
       (move-result-pseudo-object v1)
       (return-object v1)))
  )");
  m_cc->add_method(foo_self);
  auto* observe = assembler::method_from_string(R"(
    (method (public) "LFoo;.observe:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(observe);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest, objectStoredIntoExistingObjectBlocksInference) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // class Box {
  //   static Box LAST;
  //   static int seen;
  //   Foo owner;
  //   static void poll() { seen = LAST.owner.count; }  // sees 0
  // }
  // class Foo {
  //   final int count;
  //   Foo() { Box.LAST.owner = this; Box.poll(); count = 7; }
  // }
  // When Box.LAST already refers to a Box, poll() reaches the new Foo through
  // LAST.owner and reads count while it is still 0. Box.LAST is no part of
  // the Foo, so storing the Foo into its field is an escape, as in
  // button.listener = this.
  auto* box_type = DexType::make_type("LBox;");
  ClassCreator box_cc(box_type);
  box_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LBox;.LAST:LBox;", &box_cc);
  create_field_with_zero_value("LBox;.seen:I", &box_cc);
  auto* owner_ref = DexField::make_field("LBox;.owner:LFoo;");
  auto* owner_field = owner_ref->make_concrete(ACC_PUBLIC);
  box_cc.add_field(owner_field);
  auto* poll = assembler::method_from_string(R"(
    (method (public static) "LBox;.poll:()V"
      ((sget-object "LBox;.LAST:LBox;")
       (move-result-pseudo-object v0)
       (iget-object v0 "LBox;.owner:LFoo;")
       (move-result-pseudo-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v2)
       (sput v2 "LBox;.seen:I")
       (return-void)))
  )");
  box_cc.add_method(poll);
  auto* box = box_cc.create();
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (sget-object "LBox;.LAST:LBox;")
       (move-result-pseudo-object v1)
       (iput-object v0 v1 "LBox;.owner:LFoo;")
       (invoke-static () "LBox;.poll:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(poll->get_code());

  run({box, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(poll->get_code()), original);
}

TEST_F(FinalInlineTest, objectStoredIntoMaybeExistingObjectBlocksInference) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // class Holder {
  //   static Foo EXISTING;
  //   static int seen;
  //   static void poll() {
  //     if (EXISTING != null) seen = EXISTING.self.count;
  //   }
  // }
  // class Foo {
  //   final int count;
  //   Foo self;
  //   Foo(boolean flag) {
  //     (flag ? this : Holder.EXISTING).self = this;
  //     Holder.poll();
  //     count = 7;
  //   }
  // }
  // After `Holder.EXISTING = new Foo(true); new Foo(false);`, the second
  // constructor stores the new Foo into the first Foo's self field. poll()
  // then reads the new Foo's count while it is still 0. The target may be
  // the Foo or Holder.EXISTING, so the store may put the new Foo into an
  // object that already exists: an escape.
  auto* holder_type = DexType::make_type("LHolder;");
  ClassCreator holder_cc(holder_type);
  holder_cc.set_super(type::java_lang_Object());
  create_field_with_zero_value("LHolder;.EXISTING:LFoo;", &holder_cc);
  create_field_with_zero_value("LHolder;.seen:I", &holder_cc);
  auto* poll = assembler::method_from_string(R"(
    (method (public static) "LHolder;.poll:()V"
      ((sget-object "LHolder;.EXISTING:LFoo;")
       (move-result-pseudo-object v0)
       (if-eqz v0 :done)
       (iget-object v0 "LFoo;.self:LFoo;")
       (move-result-pseudo-object v1)
       (iget v1 "LFoo;.count:I")
       (move-result-pseudo v2)
       (sput v2 "LHolder;.seen:I")
       (:done)
       (return-void)))
  )");
  holder_cc.add_method(poll);
  auto* holder = holder_cc.create();
  add_count_field();
  add_instance_field("LFoo;.self:LFoo;", ACC_PUBLIC);
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(Z)V"
      ((load-param-object v0)
       (load-param v1)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (move-object v2 v0)
       (if-nez v1 :store)
       (sget-object "LHolder;.EXISTING:LFoo;")
       (move-result-pseudo-object v2)
       (:store)
       (iput-object v0 v2 "LFoo;.self:LFoo;")
       (invoke-static () "LHolder;.poll:()V")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(poll->get_code());

  run({holder, cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(poll->get_code()), original);
}

TEST_F(FinalInlineTest, objectStoredIntoExternalFieldBlocksInference) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // public class ExtTagged {  // external
  //   public Object tag;
  //   public ExtTagged() {}
  // }
  // class Foo extends ExtTagged {
  //   final int count;
  //   Foo() { super(); tag = this; count = 7; }
  //   static int getCount(Foo foo) { return foo.count; }
  // }
  // External code may read the Foo stored in ExtTagged.tag. Foo() first
  // passes `this` to ExtTagged(), whose code Redex cannot inspect. That call
  // alone keeps the read of count in getCount().
  // objectStoredIntoExternalFieldIsObserved checks that `tag = this` is also
  // recorded for count.
  auto* ext_type = DexType::make_type("LExtTagged;");
  ClassCreator ext_cc(ext_type);
  ext_cc.set_super(type::java_lang_Object());
  ext_cc.set_external();
  add_external_method(&ext_cc, "LExtTagged;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  auto* tag_ref = DexField::make_field("LExtTagged;.tag:Ljava/lang/Object;");
  auto* tag = dynamic_cast<DexField*>(tag_ref);
  tag->set_access(ACC_PUBLIC);
  tag->set_external();
  ext_cc.add_field(tag);
  auto* ext = ext_cc.create();
  m_cc->set_super(ext->get_type());
  add_count_field();
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtTagged;.<init>:()V")
       (iput-object v0 v0 "LExtTagged;.tag:Ljava/lang/Object;")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* reader = add_count_reader();
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(reader->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(reader->get_code()), original);
}

TEST_F(FinalInlineTest, objectStoredIntoExternalFieldIsObserved) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // The classes of objectStoredIntoExternalFieldBlocksInference:
  //   public class ExtTagged { public Object tag; public ExtTagged() {} }
  //   class Foo extends ExtTagged {
  //     final int count;
  //     Foo() { super(); tag = this; count = 7; }
  //   }
  // Foo() calls ExtTagged() before storing `this` in the external field tag.
  // The check treats both instructions as possible escapes. Its entries for
  // count must be exactly that call and that store.
  auto* ext_type = DexType::make_type("LExtTagged;");
  ClassCreator ext_cc(ext_type);
  ext_cc.set_super(type::java_lang_Object());
  ext_cc.set_external();
  add_external_method(&ext_cc, "LExtTagged;.<init>:()V",
                      ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  auto* tag_ref = DexField::make_field("LExtTagged;.tag:Ljava/lang/Object;");
  auto* tag = dynamic_cast<DexField*>(tag_ref);
  tag->set_access(ACC_PUBLIC);
  tag->set_external();
  ext_cc.add_field(tag);
  auto* ext = ext_cc.create();
  m_cc->set_super(ext->get_type());
  add_count_field();
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtTagged;.<init>:()V")
       (iput-object v0 v0 "LExtTagged;.tag:Ljava/lang/Object;")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(ctor);
  const Scope scope{m_cc->create()};
  const auto calls = find_insns(ctor, OPCODE_INVOKE_DIRECT);
  const auto stores = find_insns(ctor, OPCODE_IPUT_OBJECT);

  auto observed_from = gather_observed_from(scope);

  std::set<const IRInstruction*> expected(calls.begin(), calls.end());
  expected.insert(stores.begin(), stores.end());
  EXPECT_EQ(observed_from[DexField::get_field("LFoo;.count:I")], expected);
}

TEST_F(FinalInlineTest, objectStoredIntoItsOwnFieldByCalleeBlocksInference) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // class Foo {
  //   static int observed;
  //   final int count;
  //   Foo self;
  //   Foo() { initSelf(); self.observe(); count = 7; }
  //   private void initSelf() { self = this; }
  //   void observe() { observed = count; }  // sees 0
  // }
  // The store into self happens in a method the constructor calls, and the
  // later load of self yields the Foo.
  add_count_field();
  add_instance_field("LFoo;.self:LFoo;");
  create_field_with_zero_value("LFoo;.observed:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (invoke-direct (v0) "LFoo;.initSelf:()V")
       (iget-object v0 "LFoo;.self:LFoo;")
       (move-result-pseudo-object v1)
       (invoke-virtual (v1) "LFoo;.observe:()V")
       (const v2 7)
       (iput v2 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo_init_self = assembler::method_from_string(R"(
    (method (private) "LFoo;.initSelf:()V"
      ((load-param-object v0)
       (iput-object v0 v0 "LFoo;.self:LFoo;")
       (return-void)))
  )");
  m_cc->add_method(foo_init_self);
  auto* observe = assembler::method_from_string(R"(
    (method (public) "LFoo;.observe:()V"
      ((load-param-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.observed:I")
       (return-void)))
  )");
  m_cc->add_method(observe);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(observe->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(observe->get_code()), original);
}

TEST_F(FinalInlineTest,
       objectStoredIntoItsOwnFieldAfterPublishingConstructorBlocksInference) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // final class Foo extends ExtBase {
  //   static int seen;
  //   final int count;
  //   Foo self;
  //   Foo() { super(); self = this; inspect(); count = 7; }
  //   static void inspect() { seen = ((Foo) ExtBase.last).self.count; }
  // }
  // ExtBase() stores the Foo in ExtBase.last, so inspect() reaches self, and
  // the Foo through it, although it receives no part of the Foo. The store
  // into self is no escape, but the call of ExtBase() is one: every field
  // counts as read from there on, before count is 7.
  auto* base = create_publishing_base();
  m_cc->set_super(base->get_type());
  m_cc->set_access(ACC_PUBLIC | ACC_FINAL);
  add_count_field();
  add_instance_field("LFoo;.self:LFoo;");
  create_field_with_zero_value("LFoo;.seen:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LExtBase;.<init>:()V")
       (iput-object v0 v0 "LFoo;.self:LFoo;")
       (invoke-static () "LFoo;.inspect:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* inspect = assembler::method_from_string(R"(
    (method (public static) "LFoo;.inspect:()V"
      ((sget-object "LExtBase;.last:LExtBase;")
       (move-result-pseudo-object v0)
       (check-cast v0 "LFoo;")
       (move-result-pseudo-object v0)
       (iget-object v0 "LFoo;.self:LFoo;")
       (move-result-pseudo-object v0)
       (iget v0 "LFoo;.count:I")
       (move-result-pseudo v1)
       (sput v1 "LFoo;.seen:I")
       (return-void)))
  )");
  m_cc->add_method(inspect);
  auto* cls = m_cc->create();
  const auto original = assembler::to_s_expr(inspect->get_code());

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(inspect->get_code()), original);
}

TEST_F(FinalInlineTest, objectParameterWithMissingSuperclassBlocksInference) {
  // Java-like code where Foo's superclass is missing from the input, so the
  // input does not show that a Foo is an Object:
  //   class Foo extends MissingBase {
  //     static int seen;
  //     final int count;
  //     Foo() { Helper.keep(this); count = 7; }
  //   }
  //   class Helper {
  //     static void keep(Object o) { read(o); }
  //     static void read(Object o) { Foo.seen = ((Foo) o).count; }  // sees 0
  //   }
  // Foo() calls MissingBase's constructor before it stores 7 in count. Redex
  // has no code for that constructor, so the check already treats count as
  // possibly read there. So this test passes even when the check does not
  // count Object as a possible supertype of Foo.
  auto* helper = assembler::class_from_string(R"(
    (class (public) "LHelper;"
      (method (public static) "LHelper;.keep:(Ljava/lang/Object;)V"
        ((load-param-object v0)
         (invoke-static (v0) "LHelper;.read:(Ljava/lang/Object;)V")
         (return-void)))
      (method (public static) "LHelper;.read:(Ljava/lang/Object;)V"
        ((load-param-object v0)
         (check-cast v0 "LFoo;")
         (move-result-pseudo-object v1)
         (iget v1 "LFoo;.count:I")
         (move-result-pseudo v2)
         (sput v2 "LFoo;.seen:I")
         (return-void)))
    )
  )");
  auto* missing_base_type = DexType::make_type("LMissingBase;");
  m_cc->set_super(missing_base_type);
  auto* count_ref = DexField::make_field("LFoo;.count:I");
  auto* count_field = count_ref->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(count_field);
  create_field_with_zero_value("LFoo;.seen:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LMissingBase;.<init>:()V")
       (invoke-static (v0) "LHelper;.keep:(Ljava/lang/Object;)V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* foo = m_cc->create();
  auto* read = helper->find_method_from_simple_deobfuscated_name("read");
  const auto original = assembler::to_s_expr(read->get_code());

  run({helper, foo}, nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, objectReturnWithMissingSuperclassBlocksInference) {
  // Java-like code where Foo's superclass is missing from the input, so the
  // input does not show that a Foo is an Object:
  //   class Foo extends MissingBase {
  //     static int seen;
  //     final int count;
  //     Foo() { Helper.saved = Helper.id(this); Helper.readSaved(); count = 7;
  //     }
  //   }
  //   class Helper {
  //     static Object saved;
  //     static Object id(Object o) { return o; }
  //     static void readSaved() { read(saved); }
  //     static void read(Object o) { Foo.seen = ((Foo) o).count; }  // sees 0
  //   }
  // Foo() calls MissingBase's constructor before it stores 7 in count. Redex
  // has no code for that constructor, so the check already treats count as
  // possibly read there. So this test passes even when the check does not
  // count Object as a possible supertype of Foo.
  auto* helper = assembler::class_from_string(R"(
    (class (public) "LHelper;"
      (method (public static) "LHelper;.id:(Ljava/lang/Object;)Ljava/lang/Object;"
        ((load-param-object v0)
         (return-object v0)))
      (method (public static) "LHelper;.readSaved:()V"
        ((sget-object "LHelper;.saved:Ljava/lang/Object;")
         (move-result-pseudo-object v0)
         (invoke-static (v0) "LHelper;.read:(Ljava/lang/Object;)V")
         (return-void)))
      (method (public static) "LHelper;.read:(Ljava/lang/Object;)V"
        ((load-param-object v0)
         (check-cast v0 "LFoo;")
         (move-result-pseudo-object v1)
         (iget v1 "LFoo;.count:I")
         (move-result-pseudo v2)
         (sput v2 "LFoo;.seen:I")
         (return-void)))
    )
  )");
  auto* missing_base_type = DexType::make_type("LMissingBase;");
  m_cc->set_super(missing_base_type);
  auto* count_ref = DexField::make_field("LFoo;.count:I");
  auto* count_field = count_ref->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(count_field);
  create_field_with_zero_value("LFoo;.seen:I", m_cc.get());
  auto* foo_ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
      ((load-param-object v0)
       (invoke-direct (v0) "LMissingBase;.<init>:()V")
       (invoke-static (v0) "LHelper;.id:(Ljava/lang/Object;)Ljava/lang/Object;")
       (move-result-object v4)
       (sput-object v4 "LHelper;.saved:Ljava/lang/Object;")
       (invoke-static () "LHelper;.readSaved:()V")
       (const v1 7)
       (iput v1 v0 "LFoo;.count:I")
       (return-void)))
  )");
  m_cc->add_method(foo_ctor);
  auto* saved_ref = DexField::make_field("LHelper;.saved:Ljava/lang/Object;");
  auto* saved_field = saved_ref->make_concrete(ACC_PUBLIC | ACC_STATIC);
  helper->add_field(saved_field);
  auto* foo = m_cc->create();
  auto* read = helper->find_method_from_simple_deobfuscated_name("read");
  const auto original = assembler::to_s_expr(read->get_code());

  run({helper, foo}, nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

TEST_F(FinalInlineTest, earlyReadsDoNotDependOnOverrideOrder) {
  g_redex->relaxed_constructor_this_escape_check = true;
  // Java-like code:
  //   class P { Foo pick(Foo f) { return null; } }
  //   class V extends P { Foo pick(Foo f) { return f.a; } }
  //   class Y extends P { Foo pick(Foo f) { return f; } }
  //   class Foo {
  //     static Foo saved;
  //     final int count;
  //     Foo a;
  //     Foo b;
  //     Foo(P p, V v) {
  //       saved = b;
  //       a = this;
  //       count = 7;
  //       p.pick(this);
  //       work(this, v);
  //     }
  //     static void work(Foo f, V v) { saved = v.pick(f); fill(f); }
  //     static void fill(Foo f) { f.b = f; }
  //   }
  // At p.pick(this), the search over P.pick's overrides can stop at Y.pick,
  // which returns f. If it tries V.pick first, it summarizes V.pick before
  // the check records that `a` may hold `this`: record_new_parts runs only
  // after the constructor's analysis. That first-run summary says V.pick
  // cannot return the object. Once the check records `a = this`, the answer is
  // stale. Reusing it while analyzing work() would hide the escape at
  // `saved = v.pick(f)`. The check would then follow fill() and learn that b
  // may hold `this`. On the next run it would flag `saved = b`. Clearing the
  // summaries makes both orders report the same number of constructor
  // instructions for `count`.
  auto make_picker = [](const char* name, DexType* super, const char* body) {
    ClassCreator cc(DexType::make_type(name));
    cc.set_super(super);
    auto* method = assembler::method_from_string(body);
    cc.add_method(method);
    return std::pair{cc.create(), method};
  };
  auto [p, pick] = make_picker("LP;", type::java_lang_Object(), R"(
    (method (public) "LP;.pick:(LFoo;)LFoo;"
      ((load-param-object v0)
       (load-param-object v1)
       (const v2 0)
       (return-object v2)))
  )");
  auto [v, via] = make_picker("LV;", p->get_type(), R"(
    (method (public) "LV;.pick:(LFoo;)LFoo;"
      ((load-param-object v0)
       (load-param-object v1)
       (iget-object v1 "LFoo;.a:LFoo;")
       (move-result-pseudo-object v2)
       (return-object v2)))
  )");
  auto [y, yes] = make_picker("LY;", p->get_type(), R"(
    (method (public) "LY;.pick:(LFoo;)LFoo;"
      ((load-param-object v0)
       (load-param-object v1)
       (return-object v1)))
  )");
  auto* count = DexField::make_field("LFoo;.count:I")
                    ->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(count);
  add_instance_field("LFoo;.a:LFoo;", ACC_PUBLIC);
  add_instance_field("LFoo;.b:LFoo;", ACC_PUBLIC);
  create_field_with_zero_value("LFoo;.saved:LFoo;", m_cc.get());
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:(LP;LV;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param-object v2)
       (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
       (iget-object v0 "LFoo;.b:LFoo;")
       (move-result-pseudo-object v3)
       (sput-object v3 "LFoo;.saved:LFoo;")
       (iput-object v0 v0 "LFoo;.a:LFoo;")
       (const v3 7)
       (iput v3 v0 "LFoo;.count:I")
       (invoke-virtual (v1 v0) "LP;.pick:(LFoo;)LFoo;")
       (invoke-static (v0 v2) "LFoo;.work:(LFoo;LV;)V")
       (return-void)))
  )");
  m_cc->add_method(ctor);
  const auto work_calls = find_insns(ctor, OPCODE_INVOKE_STATIC);
  const auto self_stores = find_insns(ctor, OPCODE_IPUT_OBJECT);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.work:(LFoo;LV;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (invoke-virtual (v1 v0) "LV;.pick:(LFoo;)LFoo;")
       (move-result-object v2)
       (sput-object v2 "LFoo;.saved:LFoo;")
       (invoke-static (v0) "LFoo;.fill:(LFoo;)V")
       (return-void)))
  )"));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.fill:(LFoo;)V"
      ((load-param-object v0)
       (iput-object v0 v0 "LFoo;.b:LFoo;")
       (return-void)))
  )"));
  const Scope scope{p, v, y, m_cc->create()};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  // Builds an override graph that adds `overrides`, in order, as overrides of
  // P.pick, and returns the constructor instructions that observed_from lists
  // for `count`.
  auto observed_for_count = [&](std::initializer_list<DexMethod*> overrides) {
    method_override_graph::Graph graph;
    for (auto* override_method : overrides) {
      graph.add_edge(pick, override_method);
    }
    auto result = constant_propagation::gather_inferable_ifields(scope, {count},
                                                                 {}, graph);
    auto it = result.observed_from.find(count);
    return it == result.observed_from.end()
               ? std::set<const IRInstruction*>()
               : std::set<const IRInstruction*>(it->second.begin(),
                                                it->second.end());
  };
  EXPECT_EQ(observed_for_count({via, yes}).size(),
            observed_for_count({yes, via}).size());
  // This graph lists only V.pick as an override of P.pick, so there is no
  // order of overrides to vary. The first run summarizes V.pick before
  // record_new_parts records that `a` may hold `this`, so that summary says
  // V.pick cannot return the object. Clearing the summaries when `a` is
  // recorded lets work()'s check find the escape at `saved = v.pick(f)`, so
  // the call of work() is the only instruction listed for `count`. A stale
  // summary would hide that escape; the check would then follow fill(),
  // learn that `b` may hold `this`, and flag `saved = b` on the next run.
  EXPECT_EQ(
      observed_for_count({via}),
      std::set<const IRInstruction*>(work_calls.begin(), work_calls.end()));
  // Without relaxed_constructor_this_escape_check, the check counts
  // `a = this` as an escape, and also `f.b = f` in fill(), which work()
  // calls. It does not follow `this` through `a`, so it does not treat the
  // result of V.pick as `this`. For all three override graphs, the check lists
  // the same two instructions for `count`: the store into `a` and the call of
  // work().
  g_redex->relaxed_constructor_this_escape_check = false;
  std::set<const IRInstruction*> expected_by_default(work_calls.begin(),
                                                     work_calls.end());
  expected_by_default.insert(self_stores.begin(), self_stores.end());
  EXPECT_EQ(observed_for_count({via, yes}), expected_by_default);
  EXPECT_EQ(observed_for_count({yes, via}), expected_by_default);
  EXPECT_EQ(observed_for_count({via}), expected_by_default);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
}
