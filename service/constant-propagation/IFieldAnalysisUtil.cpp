/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "IFieldAnalysisUtil.h"

#include <algorithm>
#include <optional>
#include <queue>

#include <sparta/SmallSortedSetAbstractDomain.h>

#include "ClassHierarchy.h"
#include "ConcurrentContainers.h"
#include "Debug.h"
#include "LiveRange.h"
#include "MethodOverrideGraph.h"
#include "MethodUtil.h"
#include "RedexContext.h"
#include "Resolver.h"
#include "Show.h"
#include "TypeUtil.h"
#include "Walkers.h"

namespace {

/*
 * The types that `this` may be an instance of in a class's constructor, as far
 * as the class definitions show (see DispatchTargets::this_types()), and
 * whether a superclass missing from the input hides the types above it.
 */
struct ThisTypes {
  UnorderedSet<const DexType*> known;
  bool extends_missing_class{false};

  bool contains(const DexType* type) const { return known.contains(type); }
  auto insert(const DexType* type) { return known.insert(type); }
};

/*
 * A virtual or interface call runs the method its receiver's class implements,
 * not necessarily the method it resolves to. When the receiver is an instance
 * of a given class, which `this` is in that class's constructor, the call can
 * also run the implementation the class inherits, or an override declared in
 * the class, in one of its subclasses, or as a default method of an interface
 * that one of them implements. When the receiver may be another object, the
 * call can run any override of the method it resolves to.
 */
class DispatchTargets {
 public:
  DispatchTargets(const method_override_graph::Graph& graph,
                  const ClassHierarchy& hierarchy,
                  const DexClass* cls)
      : m_graph(graph),
        m_type(cls->get_type()),
        m_classes(get_all_children(hierarchy, m_type)) {
    m_classes.insert(m_type);
    collect_inherited_candidates(cls);
    collect_subclass_types();
  }

  // The types that `this` may be an instance of in the class's constructor,
  // as far as the class definitions show: the class, its superclasses, its
  // known subclasses, and the interfaces they implement. A superclass or
  // interface missing from the input is included, but the types above it are
  // not (see check_this::may_be_instance_of).
  const ThisTypes& this_types() const { return m_this_types; }

  // Whether the class, a superclass or a subclass implements an interface
  // missing from the input. this_types() may then lack some types that `this`
  // may have: the superinterfaces of that interface.
  bool implements_missing_interface() const {
    return m_implements_missing_interface;
  }

  // Whether `insn` may run a method other than the one it resolves to.
  static bool dispatches(const IRInstruction* insn) {
    auto op = insn->opcode();
    return op == OPCODE_INVOKE_VIRTUAL || op == OPCODE_INVOKE_INTERFACE;
  }

  // Calls `f` on each method other than `callee` that `insn` may run; `insn`
  // resolves to `callee`. These are the methods that can run on an instance
  // of the class. When `any_receiver` is set, the receiver may be another
  // object, so they also include every non-abstract override of `callee`.
  // `f` gets nullptr when the class's inherited implementation is unknown.
  template <typename F>
  void for_each_other_target(const IRInstruction* insn,
                             const DexMethod* callee,
                             bool any_receiver,
                             const F& f) const {
    if (callee == nullptr || !dispatches(insn)) {
      return;
    }
    for_each_inherited_implementation(callee, [&](const DexMethod* method) {
      if (method != callee) {
        f(method);
      }
    });
    if (any_receiver) {
      for_each_other_target_on_any_receiver(callee, f);
      return;
    }
    // Abstract methods never run.
    method_override_graph::all_overriding_methods(
        m_graph,
        callee,
        [&](const DexMethod* method) {
          if (!is_abstract(method)) {
            f(method);
          }
          return true;
        },
        /* include_interfaces */ true,
        /* base_type */ m_type);
    for_each_overriding_default_method(callee, f);
  }

 private:
  // Calls `f` on each default method that overrides `callee` and may run on an
  // instance of the class: one whose interface the class or a subclass
  // implements. The `base_type` filter above keeps only methods whose class,
  // or a class they implement an interface method for, is the class or a
  // subclass, so it leaves these out. This ignores class methods that shadow
  // the default method, which only adds methods to check.
  template <typename F>
  void for_each_overriding_default_method(const DexMethod* callee,
                                          const F& f) const {
    // Only interface methods have default methods overriding them.
    if (!m_graph.get_node(callee).is_interface) {
      return;
    }
    method_override_graph::all_overriding_methods(
        m_graph,
        callee,
        [&](const DexMethod* method) {
          if (!is_abstract(method) && m_graph.get_node(method).is_interface &&
              is_implemented_in_hierarchy(method->get_class())) {
            f(method);
          }
          return true;
        },
        /* include_interfaces */ true);
  }

  // Calls `f` on each non-abstract override of `callee` in the override graph,
  // any of which may run when the receiver may be another object. Relies on L10
  // (specbreaker.md): no type missing from the input extends or implements a
  // class or interface of the app, so a type missing from the input cannot
  // override a method of the app. The override graph follows only the classes
  // in the analysis's scope and their supertypes, so it can miss overrides in
  // external classes and interfaces that are not among them. This check assumes
  // that no such external class or interface overrides a method of the app. A
  // proxy can implement an app interface at run time (B09). Walking the known
  // overrides of that interface method does not follow the proxy's call to its
  // handler. visit_method treats an abstract declaration as unknown and checks
  // the body of an optimizable default method.
  template <typename F>
  void for_each_other_target_on_any_receiver(const DexMethod* callee,
                                             const F& f) const {
    method_override_graph::all_overriding_methods(
        m_graph,
        callee,
        [&](const DexMethod* method) {
          if (!is_abstract(method)) {
            f(method);
          }
          return true;
        },
        /* include_interfaces */ true);
  }

  // Whether `intf`, an interface with a definition, is in this_types(): whether
  // the class, a superclass or a subclass implements it. It returns false for
  // an interface that the class implements only through a superclass or
  // interface missing from the input.
  bool is_implemented_in_hierarchy(const DexType* intf) const {
    return m_this_types.contains(intf);
  }

  static bool matches(const DexMethod* method, const DexMethod* callee) {
    return method->get_name() == callee->get_name() &&
           method->get_proto() == callee->get_proto();
  }

  // Collects the classes of the superclass chain, the default methods of all
  // interfaces they implement, and the types of both in this_types(). A
  // superclass or interface without a definition makes the class's inherited
  // implementations unknown.
  void collect_inherited_candidates(const DexClass* cls) {
    std::vector<const DexType*> interfaces;
    while (cls != nullptr) {
      m_superclass_chain.push_back(cls);
      m_this_types.insert(cls->get_type());
      for (const auto* intf : *cls->get_interfaces()) {
        interfaces.push_back(intf);
      }
      const auto* super_type = cls->get_super_class();
      cls = super_type == nullptr ? nullptr : type_class(super_type);
      if (super_type != nullptr && cls == nullptr) {
        m_this_types.insert(super_type);
        m_inherited_known = false;
        m_this_types.extends_missing_class = true;
      }
    }
    const bool missing_interface =
        add_interfaces(std::move(interfaces), [&](const DexClass* intf_cls) {
          for (const auto* method : intf_cls->get_vmethods()) {
            if (!is_abstract(method)) {
              m_default_methods.push_back(method);
            }
          }
        });
    if (missing_interface) {
      m_inherited_known = false;
      m_implements_missing_interface = true;
    }
  }

  // Adds the class, its subclasses and the interfaces they implement to
  // this_types(). Must run after collect_inherited_candidates(): both pass
  // this_types() to add_interfaces() as the interfaces already seen, and
  // add_interfaces() calls `f` and reports a missing interface only for an
  // interface it adds. Run first, this would make
  // collect_inherited_candidates() skip the interfaces that both reach, and
  // lose their default methods and whether one of them is missing.
  void collect_subclass_types() {
    std::vector<const DexType*> interfaces;
    for (const auto* type : m_classes) {
      m_this_types.insert(type);
      // m_classes holds the class and its subclasses, which the hierarchy
      // records from their definitions.
      const auto* subclass = type_class(type);
      redex_assert(subclass != nullptr);
      for (const auto* intf : *subclass->get_interfaces()) {
        interfaces.push_back(intf);
      }
    }
    const bool missing_interface =
        add_interfaces(std::move(interfaces), [](const DexClass*) {});
    if (missing_interface) {
      m_implements_missing_interface = true;
    }
  }

  // Adds the interfaces in `pending` and their superinterfaces to
  // this_types(), and calls `f` on each one it adds that has a definition.
  // Returns true if an interface it adds is missing from the input.
  template <typename F>
  bool add_interfaces(std::vector<const DexType*> pending, const F& f) {
    bool missing = false;
    while (!pending.empty()) {
      const auto* intf = pending.back();
      pending.pop_back();
      const bool inserted = m_this_types.insert(intf).second;
      if (!inserted) {
        continue;
      }
      const auto* intf_cls = type_class(intf);
      if (intf_cls == nullptr) {
        missing = true;
        continue;
      }
      f(intf_cls);
      for (const auto* super_intf : *intf_cls->get_interfaces()) {
        pending.push_back(super_intf);
      }
    }
    return missing;
  }

  // Calls `f` on each implementation of `callee` that the class may inherit:
  // the method declared by the nearest class of its superclass chain, or else
  // a default method of an interface it implements. When a superclass or an
  // interface has no definition, that implementation is unknown, and `f` gets
  // nullptr, which callers treat as unknown code.
  //
  // This does not use resolve_method: its search for default methods asserts
  // that every interface in the hierarchy is defined, and input apps can
  // implement interfaces whose definitions are absent.
  template <typename F>
  void for_each_inherited_implementation(const DexMethod* callee,
                                         const F& f) const {
    for (const auto* cls : m_superclass_chain) {
      for (const auto* method : cls->get_vmethods()) {
        if (matches(method, callee)) {
          // A class's method takes precedence over default methods; an
          // abstract one leaves the implementation to the subclasses.
          if (!is_abstract(method)) {
            f(method);
          }
          return;
        }
      }
    }
    if (!m_inherited_known) {
      f(nullptr);
      return;
    }
    for (const auto* method : m_default_methods) {
      if (matches(method, callee)) {
        f(method);
      }
    }
  }

  const method_override_graph::Graph& m_graph;
  const DexType* m_type;
  TypeSet m_classes;
  std::vector<const DexClass*> m_superclass_chain;
  std::vector<const DexMethod*> m_default_methods;
  bool m_inherited_known{true};
  bool m_implements_missing_interface{false};
  ThisTypes m_this_types;
};

namespace check_this {

/**
 * What a register may hold while an object is under construction:
 * - This: the object under construction;
 * - Other: anything else.
 *
 * A part is a value through which code can reach the object without an
 * escape: of the values above, only This. Until an escape, every part stays
 * in registers of the constructor and of the methods the check follows, or
 * in fields of parts. Code the check does not follow can reach such a field
 * only through a part. So, with the global option
 * relaxed_constructor_this_escape_check (RedexContext), storing a part into a
 * field of an object that is definitely a part does not count as an escape,
 * as in `this.self = this`. The field must resolve to one that a class of the
 * app declares. The check then records which parts each
 * field of a part may hold (see PartFields), because loading such a field
 * from a part may yield them. Every other store of a part, and every throw of
 * one, is an escape. A store into an object that may exist already, as in
 * `button.listener = this`, is such an escape. So is a store into a field
 * that does not resolve, or into a field that an external class declares,
 * which code of external classes may read. Without the option, the check
 * counts every store of a part into a field as an escape, so it tracks no
 * parts in fields.
 */
enum class Part : uint8_t { This, Other };
// MaxCount is the number of values, so a join never makes a set Top. Top
// arises only for a register that no instruction has set. It means every
// Part, and remove() leaves it unchanged (see remove_part()).
using PartsDomain = sparta::SmallSortedSetAbstractDomain<Part, 2>;
using ThisEnvironment =
    sparta::PatriciaTreeMapAbstractEnvironment<uint32_t, PartsDomain>;

// Maps each field of a part into which a part may be stored to the parts
// that the field may hold.
using PartFields = UnorderedMap<const DexField*, PartsDomain>;

bool may_be_part(const PartsDomain& parts) {
  return parts.contains(Part::This);
}

// Whether the value is definitely the object.
bool must_be_part(const PartsDomain& parts) {
  return parts.is_value() && !parts.empty() && !parts.contains(Part::Other);
}

// The parts among the values.
PartsDomain keep_parts(const PartsDomain& values) {
  return values.contains(Part::This) ? PartsDomain(Part::This) : PartsDomain();
}

PartsDomain remove_part(const PartsDomain& values, Part part) {
  if (!values.is_top()) {
    auto res = values;
    res.remove(part);
    return res;
  }
  PartsDomain res;
  for (auto p : {Part::This, Part::Other}) {
    if (p != part) {
      res.add(p);
    }
  }
  return res;
}

/**
 * Whether "this", the object under construction, may be an instance of the
 * type: the type is one of this_types, or may be above a superclass missing
 * from the input.
 *
 * The object's class is the app class whose constructor runs, or a subclass
 * of it. this_types comes from a class hierarchy of the app classes in the
 * analysis's scope and the external classes of the input. Relies on L10
 * (specbreaker.md): a type missing from the input is not a subtype of any
 * class or interface of the app. So when the scope holds every app class,
 * this_types has every possible subclass.
 *
 * this_types lacks two kinds of types the object may still have. One is the
 * superinterfaces of an interface missing from the input, which
 * may_be_receiver accounts for.
 *
 * The other is the classes above a superclass missing from the input, and the
 * interfaces of the missing superclass and of those classes: if Foo extends
 * HashMap and AbstractMap is missing, Object is not in this_types. Relies on
 * L10 (specbreaker.md), as above: every class or interface above the missing
 * superclass is `java.lang.Object` or is not part of the app. Below a missing
 * superclass, the check therefore accepts `Object` and every class or
 * interface that is not part of the app, without knowing which of them are
 * above it.
 */
bool may_be_instance_of(const ThisTypes& this_types, const DexType* type) {
  if (this_types.contains(type)) {
    return true;
  }
  if (!this_types.extends_missing_class) {
    return false;
  }
  return type == type::java_lang_Object() ||
         (type::is_object(type) && !type::is_array(type) &&
          type_class_internal(type) == nullptr);
}

/**
 * Whether a value of the type may be "this", the object under construction,
 * or an array that holds it. That is the case when the object may be an
 * instance of the type, or when the type is an interface: the verifier
 * accepts any reference where an interface is expected. A type without a
 * definition may be an interface. An array counts when its element type
 * may hold the object.
 */
bool may_have_this_type(const ThisTypes& this_types, const DexType* type) {
  const auto* element = type::get_element_type_if_array(type);
  // get_element_type_if_array() returns nullptr when no DexType exists for
  // the element type. Such a type has no definition, so it may be an
  // interface.
  if (element == nullptr) {
    return true;
  }
  if (!type::is_object(element)) {
    return false;
  }
  if (may_be_instance_of(this_types, element)) {
    return true;
  }
  const auto* cls = type_class(element);
  return cls == nullptr || is_interface(cls);
}

/**
 * Whether "this", the object under construction, may be an instance of the
 * type, so that a call whose receiver has that type may run on the object.
 * It accepts each type that may_be_instance_of accepts. When the object may
 * implement an interface missing from the input, it may also be an instance
 * of that interface's superinterfaces, which this_types may lack. Relies on
 * L10 (specbreaker.md): a type missing from the input is not a subtype of any
 * interface of the app, so a missing interface extends only other missing
 * types and external interfaces. The object may then be an instance of any
 * missing type or of any external interface.
 */
bool may_be_receiver(const DispatchTargets& dispatch_targets,
                     const DexType* type) {
  if (may_be_instance_of(dispatch_targets.this_types(), type)) {
    return true;
  }
  if (!dispatch_targets.implements_missing_interface()) {
    return false;
  }
  const auto* cls = type_class(type);
  return cls == nullptr || (is_interface(cls) && cls->is_external());
}

/**
 * What each object parameter's register may hold. Parameters count from 0 in
 * call order, the receiver and primitive parameters included. Parameter i
 * may hold what `params[i]` says, or anything but a part when `params` has
 * no entry for it, less "this" when its declared type cannot hold it (see
 * may_have_this_type).
 * A parameter never receives a part that its type cannot hold: a parameter
 * whose type is a class holds only instances of that class. A dispatching
 * call runs a method only on an instance of the method's class (JVMS 5.4.6).
 * The verifier checks the receiver of every other call, and each argument
 * whose declared type is a class. The method must have code.
 */
UnorderedMap<reg_t, PartsDomain> get_param_parts(
    const DexMethod* method,
    const std::vector<PartsDomain>& params,
    const ThisTypes& this_types) {
  redex_assert(method->get_code() != nullptr);
  const auto& cfg = method->get_code()->cfg();
  UnorderedMap<reg_t, PartsDomain> param_parts;
  const auto* args = method->get_proto()->get_args();
  auto arg_it = args->begin();
  bool is_receiver = !is_static(method);
  size_t index = 0;
  for (const auto& mie : InstructionIterable(cfg.get_param_instructions())) {
    always_assert_log(is_receiver || arg_it != args->end(),
                      "%s has more parameter loads than parameters",
                      SHOW(method));
    const auto* param_type = is_receiver ? method->get_class() : *arg_it++;
    is_receiver = false;
    if (mie.insn->opcode() == IOPCODE_LOAD_PARAM_OBJECT) {
      auto parts =
          index < params.size() ? params[index] : PartsDomain(Part::Other);
      if (!may_have_this_type(this_types, param_type)) {
        parts = remove_part(parts, Part::This);
      }
      param_parts.emplace(mie.insn->dest(), std::move(parts));
    }
    ++index;
  }
  return param_parts;
}

// Whether some parameter may hold a part, given what get_param_parts says.
bool receives_part(const UnorderedMap<reg_t, PartsDomain>& param_parts) {
  return unordered_any_of(param_parts,
                          [](const auto& p) { return may_be_part(p.second); });
}

/**
 * Remembers, per method, whether a call that may receive "this" may return
 * it. One answer serves every call site, whichever operand carries "this". A
 * call may return "this" when some method that it may run may return a value
 * from a parameter that may hold "this" (see get_param_parts), or from a load
 * of a field from a part (see PartFields). The only other way to return
 * "this" is to read it back from the heap outside the fields of parts, which
 * only an escape allows. EarlyReadFinder counts every field as read from each
 * escape on. It sees every escape in the constructor (check_constructor) and
 * in the methods it follows (find_invokes_on_this). A call that may give
 * "this" to unknown code, other than the constructors of Object and Enum, also
 * counts every field as read from there on. For a dispatching call to an
 * abstract method, EarlyReadFinder skips that method when may_run returns false
 * and still checks the other targets.
 *
 * Unknown code may return "this": a call that does not resolve, an unknown
 * inherited implementation (both nullptr), a method without code, and one
 * excluded from optimization (it may run code other than its body).
 *
 * Guards B01 (behaviors_that_matter.md): for a call other than invoke-custom or
 * invoke-polymorphic that may receive "this" and whose return type may hold it,
 * the result stops counting as possibly "this" only when every method the call
 * may run is app code with a summary of false. Otherwise the result counts as
 * possibly "this", so a read of a field before the constructor stores it is
 * still found.
 *
 * A cycle of calls that never returns a parameter does not return "this": if
 * a() returns b()'s result and b() returns a()'s result or null, neither
 * returns "this". Every summary starts at false, and a summary that needs
 * itself, directly or through other unfinished summaries, is solved by rounds
 * (see solve). A summary turns true only when a path of returns from a
 * parameter, from a load of a field from a part, or from unknown code needs
 * it, so the answers do not depend on the order in which the methods are
 * reached. The override graph leaves that
 * order open (its children are unordered).
 */
class ReturnSummaries {
 public:
  ReturnSummaries(const DispatchTargets& dispatch_targets,
                  const PartFields& part_fields,
                  bool relaxed_constructor_this_escape_check)
      : m_dispatch_targets(dispatch_targets),
        m_this_types(dispatch_targets.this_types()),
        m_part_fields(part_fields),
        m_relaxed_constructor_this_escape_check(
            relaxed_constructor_this_escape_check) {}

  bool may_return_this(const IRInstruction* insn, const DexMethod* caller);

  // Forgets the summaries, which depend on the part fields.
  void clear() {
    redex_assert(m_computing.empty());
    m_returns_this.clear();
    m_dispatch_returns_this.clear();
  }

 private:
  // Whether `method` may return "this": true for unknown code, the solved
  // summary if there is one, else the summary that summarize or solve
  // computes.
  bool returns_this(const DexMethod* method);

  // Runs rounds of summarize from `method` until a round reads no unfinished
  // summary or changes none, then keeps the summaries of that last round as
  // solved.
  bool solve(const DexMethod* method);

  // Summarizes the method at most once per round. Asked again in the same
  // round, it gives the method's latest summary, false until computed. A
  // callee with a solved summary gives that; any other callee is summarized
  // in the same round.
  bool summarize(const DexMethod* method);

  // Whether a target other than the callee that insn may dispatch to, on any
  // receiver, may return "this" (see DispatchTargets::for_each_other_target).
  // False when the callee is nullptr or insn does not dispatch.
  bool dispatch_returns_this(const IRInstruction* insn,
                             const DexMethod* callee);

  const DispatchTargets& m_dispatch_targets;
  const ThisTypes& m_this_types;
  const PartFields& m_part_fields;
  // Whether the check tracks parts in fields (see Part).
  const bool m_relaxed_constructor_this_escape_check;
  // The solved summaries.
  UnorderedMap<const DexMethod*, bool> m_returns_this;
  // Latest summary of each method the rounds have reached; false until
  // computed.
  UnorderedMap<const DexMethod*, bool> m_latest;
  // Methods the current round has summarized or is summarizing.
  UnorderedSet<const DexMethod*> m_summarized;
  // Methods the current round is summarizing.
  UnorderedSet<const DexMethod*> m_computing;
  // Whether the round read the summary of a method in m_computing.
  bool m_read_unfinished{false};
  // Whether the round changed a summary.
  bool m_changed{false};
  // For each callee, dispatch_returns_this's answer. Computing it may read
  // the summary of every other method that a call to the callee may run on
  // any receiver, and many calls resolve to the same callee. Only an answer
  // whose computation starts while no summary is being computed is kept:
  // every summary it reads is then solved, so the answer does not change
  // until clear().
  UnorderedMap<const DexMethod*, bool> m_dispatch_returns_this;
};

/**
 * A call that may receive a part, with what each operand may hold.
 */
struct ThisInvoke {
  const IRInstruction* insn;
  std::vector<PartsDomain> operands;
};

/**
 * Tracks what each register may hold (see Part), given what each parameter
 * may hold, and finds the calls that may receive a part, the escapes of a part,
 * the parts the method may return, and the parts it stores into fields of
 * parts. LocalPointersAnalysis cannot replace this: it treats every value
 * stored into an instance field as escaping, and this check needs stores into
 * fields of parts not to escape (see Part).
 */
class ThisObjectAnalysis final
    : public sparta::MonotonicFixpointIterator<cfg::GraphInterface,
                                               ThisEnvironment> {
 public:
  /**
   * The parameters may hold what param_parts says (see get_param_parts). A
   * call that may receive a part may also return one, unless its return type
   * rules that out or return_summaries does. When
   * relaxed_constructor_this_escape_check is true, the check treats a load
   * from a part as possibly yielding the parts that part_fields records for
   * its field, or any part when the field does not resolve. When it is false,
   * the check counts every store of a part into a field as an escape and does
   * not track parts through field loads (see Part).
   */
  ThisObjectAnalysis(const cfg::ControlFlowGraph* cfg,
                     const DexMethod* method,
                     UnorderedMap<reg_t, PartsDomain> param_parts,
                     const PartFields& part_fields,
                     bool relaxed_constructor_this_escape_check,
                     ReturnSummaries& return_summaries)
      : MonotonicFixpointIterator(*cfg, cfg->num_blocks()),
        m_method(method),
        m_param_parts(std::move(param_parts)),
        m_part_fields(part_fields),
        m_relaxed_constructor_this_escape_check(
            relaxed_constructor_this_escape_check),
        m_return_summaries(return_summaries) {}

  void analyze_node(const NodeId& node, ThisEnvironment* env) const override {
    for (auto& mie : InstructionIterable(*node)) {
      analyze_instruction(mie.insn, env);
    }
  }
  ThisEnvironment analyze_edge(
      cfg::Edge* const&,
      const ThisEnvironment& exit_state_at_source) const override {
    return exit_state_at_source;
  }

  // How a part may leave the method's registers.
  struct Uses {
    // The calls with an operand that may hold a part (see ThisInvoke).
    std::vector<ThisInvoke> invokes;
    // Instructions that may store a part into the heap outside the fields of
    // parts, or throw it, from where code that this check does not follow may
    // read it.
    std::vector<const IRInstruction*> escapes;
    // The parts that the method may return.
    PartsDomain returned;
    // The fields of parts into which the method may store parts.
    PartFields part_stores;
  };

  // To find where other code might read a field during construction,
  // track how parts (see `Part`) can leave this method's registers.
  // An unreachable store such as `Registry.saved = this` cannot expose
  // the object, so it must not make every field count as read.
  //
  // This scan visits every block. If no path from entry reaches a
  // block, its registers start with no possible values (bottom).
  // Register writes leave that state unchanged. No register there can
  // hold a part, so stores, throws, calls and returns add nothing to
  // `Uses`, with `relaxed_constructor_this_escape_check` on or off.
  //
  // `EarlyReadFinder::visit_method` scans for field reads separately.
  // Unless the method's name is in `allowlist_method_names`, that scan
  // includes unreachable blocks. It counts reads that resolve to instance
  // fields declared by the class whose constructor the check analyzes.
  Uses collect_uses() const {
    Uses uses;
    const auto* code = m_method->get_code();
    const auto& cfg = code->cfg();
    for (cfg::Block* block : cfg.blocks()) {
      auto env = get_entry_state_at(block);
      for (const auto& mie : InstructionIterable(block)) {
        IRInstruction* insn = mie.insn;
        auto op = insn->opcode();
        const auto& srcs = insn->srcs();
        if (opcode::is_an_invoke(op)) {
          std::vector<PartsDomain> operands;
          operands.reserve(srcs.size());
          for (auto src : srcs) {
            operands.push_back(env.get(src));
          }
          if (std::any_of(operands.begin(), operands.end(), may_be_part)) {
            uses.invokes.push_back({insn, std::move(operands)});
          }
        } else if (op == OPCODE_IPUT_OBJECT) {
          const auto& value = env.get(insn->src(0));
          if (may_be_part(value)) {
            const auto* field = get_part_field(insn, env.get(insn->src(1)));
            if (field == nullptr) {
              uses.escapes.push_back(insn);
            } else {
              uses.part_stores[field].join_with(keep_parts(value));
            }
          }
        } else if (op == OPCODE_SPUT_OBJECT || op == OPCODE_APUT_OBJECT) {
          if (may_be_part(env.get(insn->src(0)))) {
            uses.escapes.push_back(insn);
          }
        } else if (op == OPCODE_FILLED_NEW_ARRAY || op == OPCODE_THROW) {
          if (std::any_of(srcs.begin(), srcs.end(), [&](reg_t src) {
                return may_be_part(env.get(src));
              })) {
            uses.escapes.push_back(insn);
          }
        } else if (op == OPCODE_RETURN_OBJECT) {
          uses.returned.join_with(keep_parts(env.get(insn->src(0))));
        }
        analyze_instruction(insn, &env);
      }
    }
    return uses;
  }

 private:
  // Returns the field that the iput-object writes when
  // m_relaxed_constructor_this_escape_check is set, the target is definitely a
  // part, and the field resolves to one that a class of the app declares.
  // Returns nullptr otherwise, which makes the store an escape. Code of
  // external classes may read a field that an external class declares. If the
  // check has already counted every field as read at a superclass constructor
  // call on this path, that call alone can prevent replacing a read. The store
  // still counts as an escape. A constructor can instead call Object() directly
  // (L15, specbreaker.md). That call counts no field as read, so the store can
  // be the first point that keeps a read from being replaced.
  const DexField* get_part_field(const IRInstruction* insn,
                                 const PartsDomain& target) const {
    if (!m_relaxed_constructor_this_escape_check || !must_be_part(target)) {
      return nullptr;
    }
    const auto* field = resolve_field(insn->get_field(), FieldSearch::Instance);
    if (field == nullptr || field->is_external()) {
      return nullptr;
    }
    return field;
  }

  // The possible results of the iget-object always include Other. With
  // m_relaxed_constructor_this_escape_check, if `object` may be a part, the
  // check also includes the parts recorded for the field, or every part if the
  // field does not resolve. Without it, the check does not track parts through
  // fields: it counts every store of a part into a field as an escape, and from
  // that point on every field of the object under construction already counts
  // as read.
  PartsDomain get_loaded_parts(const IRInstruction* insn,
                               const PartsDomain& object) const {
    PartsDomain res(Part::Other);
    if (!m_relaxed_constructor_this_escape_check || !may_be_part(object)) {
      return res;
    }
    const auto* field = resolve_field(insn->get_field(), FieldSearch::Instance);
    if (field == nullptr) {
      // A store through a field that did not resolve was an escape, but the
      // load may read a field that a store resolved to.
      res.add(Part::This);
      return res;
    }
    auto it = m_part_fields.find(field);
    if (it != m_part_fields.end()) {
      res.join_with(it->second);
    }
    return res;
  }

  void analyze_instruction(IRInstruction* insn, ThisEnvironment* env) const {
    auto default_case = [&]() {
      if (insn->has_dest()) {
        env->set(insn->dest(), PartsDomain(Part::Other));
      } else if (insn->has_move_result_any()) {
        env->set(RESULT_REGISTER, PartsDomain(Part::Other));
      }
    };
    switch (insn->opcode()) {
    case OPCODE_MOVE_OBJECT: {
      env->set(insn->dest(), env->get(insn->src(0)));
      break;
    }
    case IOPCODE_LOAD_PARAM_OBJECT: {
      auto it = m_param_parts.find(insn->dest());
      env->set(insn->dest(), it == m_param_parts.end()
                                 ? PartsDomain(Part::Other)
                                 : it->second);
      break;
    }
    case OPCODE_CHECK_CAST: {
      env->set(RESULT_REGISTER, env->get(insn->src(0)));
      break;
    }
    case IOPCODE_MOVE_RESULT_PSEUDO_OBJECT:
    case OPCODE_MOVE_RESULT_OBJECT: {
      env->set(insn->dest(), env->get(RESULT_REGISTER));
      break;
    }
    case OPCODE_IGET_OBJECT: {
      env->set(RESULT_REGISTER, get_loaded_parts(insn, env->get(insn->src(0))));
      break;
    }
    default: {
      // The result of an invoke-custom or invoke-polymorphic is not tracked:
      // EarlyReadFinder counts such a call that may receive "this" as a read
      // of every field, so its result needs no tracking.
      if (!opcode::is_a_method_invoke(insn->opcode())) {
        default_case();
        break;
      }
      analyze_invoke(insn, env);
      break;
    }
    }
  }

  void analyze_invoke(IRInstruction* insn, ThisEnvironment* env) const {
    PartsDomain result(Part::Other);
    if (std::any_of(insn->srcs().begin(), insn->srcs().end(),
                    [&](reg_t src) { return may_be_part(env->get(src)); })) {
      const bool may_return_this =
          m_return_summaries.may_return_this(insn, m_method);
      if (may_return_this) {
        result.add(Part::This);
      }
    }
    env->set(RESULT_REGISTER, std::move(result));
  }

  const DexMethod* m_method;
  const UnorderedMap<reg_t, PartsDomain> m_param_parts;
  const PartFields& m_part_fields;
  const bool m_relaxed_constructor_this_escape_check;
  ReturnSummaries& m_return_summaries;
};

bool ReturnSummaries::may_return_this(const IRInstruction* insn,
                                      const DexMethod* caller) {
  if (!may_have_this_type(m_this_types,
                          insn->get_method()->get_proto()->get_rtype())) {
    return false;
  }
  const auto* callee = resolve_invoke_method(insn, caller);
  const bool callee_returns_this = returns_this(callee);
  if (callee_returns_this) {
    return true;
  }
  const bool other_target_returns_this = dispatch_returns_this(insn, callee);
  return other_target_returns_this;
}

bool ReturnSummaries::dispatch_returns_this(const IRInstruction* insn,
                                            const DexMethod* callee) {
  if (callee == nullptr || !DispatchTargets::dispatches(insn)) {
    return false;
  }
  auto it = m_dispatch_returns_this.find(callee);
  if (it != m_dispatch_returns_this.end()) {
    return it->second;
  }
  // While a summary is being computed, the targets' summaries may still change.
  const bool solving = !m_computing.empty();
  bool res = false;
  // "this" may be an argument rather than the receiver, so the receiver
  // may be any object.
  m_dispatch_targets.for_each_other_target(
      insn, callee, /* any_receiver */ true, [&](const DexMethod* target) {
        if (res) {
          return;
        }
        const bool target_returns_this = returns_this(target);
        res = target_returns_this;
      });
  if (!solving) {
    m_dispatch_returns_this.emplace(callee, res);
  }
  return res;
}

bool ReturnSummaries::returns_this(const DexMethod* method) {
  // Unknown code may return "this" (see ReturnSummaries). So does an abstract
  // method: is_optimizable requires code, so this does not look at the
  // abstract method's overrides, and only methods with code reach summarize.
  if (method == nullptr || !method::is_optimizable(method)) {
    return true;
  }
  auto it = m_returns_this.find(method);
  if (it != m_returns_this.end()) {
    return it->second;
  }
  // A method reached while a summary is being computed joins that round.
  return m_computing.empty() ? solve(method) : summarize(method);
}

bool ReturnSummaries::solve(const DexMethod* method) {
  // Each round summarizes every method it reaches once. A method still being
  // summarized gives the summary an earlier round computed for it, false at
  // first. Summaries only turn from false to true, so the rounds end: at a
  // round that read no unfinished summary, or that changed none. Only the
  // methods that this last round summarized are solved. An earlier round may
  // have reached others, but may_return_this asks for no further summary once
  // a target of the call may return "this", so a summary that turns true can
  // keep later rounds from a method. The latest summary of such a method may be
  // out of date.
  do {
    m_summarized.clear();
    m_read_unfinished = false;
    m_changed = false;
    summarize(method);
  } while (m_read_unfinished && m_changed);
  for (const auto* summarized : UnorderedIterable(m_summarized)) {
    m_returns_this.emplace(summarized, m_latest.at(summarized));
  }
  m_latest.clear();
  m_summarized.clear();
  return m_returns_this.at(method);
}

bool ReturnSummaries::summarize(const DexMethod* method) {
  const bool first_visit = m_summarized.insert(method).second;
  if (!first_visit) {
    if (m_computing.contains(method)) {
      m_read_unfinished = true;
    }
    auto it = m_latest.find(method);
    return it != m_latest.end() && it->second;
  }
  std::vector<PartsDomain> params(
      method->get_proto()->get_args()->size() + (is_static(method) ? 0 : 1),
      PartsDomain{Part::This, Part::Other});
  auto param_parts = get_param_parts(method, params, m_this_types);
  bool res = false;
  // A method with no parameter that may hold "this" cannot return it, so it
  // needs no analysis.
  if (receives_part(param_parts)) {
    m_computing.insert(method);
    // This recurses once per method of a call chain that passes "this" on,
    // as EarlyReadFinder::visit_method already does for the calls it follows.
    ThisObjectAnalysis fixpoint(&method->get_code()->cfg(), method,
                                std::move(param_parts), m_part_fields,
                                m_relaxed_constructor_this_escape_check, *this);
    fixpoint.run(ThisEnvironment());
    res = fixpoint.collect_uses().returned.contains(Part::This);
    m_computing.erase(method);
  }
  auto& latest = m_latest[method];
  if (latest != res) {
    latest = res;
    m_changed = true;
  }
  return res;
}
} // namespace check_this

/**
 * all_implemented checks an abstract method declared by an app class that is
 * not an interface. It returns true only when, for every non-abstract app
 * subclass, the nearest declaration of the method in the subclass or a
 * superclass is an app method with code, not excluded from optimization, that
 * overrides the abstract method (see implements_in_input). It returns false
 * when such a nearest declaration is:
 * - the abstract method itself, which has no code (this can happen after
 *   inconsistent separate compilation);
 * - a declaration without code, such as a native method;
 * - a method excluded from optimization, whose code at run time may differ
 *   from its body;
 * - for a package-private method, a declaration in another package. Such a
 *   declaration can still override the method through an intermediate class
 *   (JVMS 5.4.5), but implements_in_input does not check for that, so
 *   all_implemented returns false.
 * EarlyReadFinder::may_run uses the negation: it is true when all_implemented
 * returns false. It is also true, without consulting all_implemented, for an
 * interface method and for a method that is unresolved, external, not
 * abstract or excluded from optimization. This class does not use
 * method_override_graph::resolve_call_targets, because that function leaves
 * out a resolution to the abstract method, and here such a resolution counts
 * as unseen code. Thread-safe.
 */
class AbstractTypeImplementations {
 public:
  // concrete_subtypes maps each app class that declares an abstract method
  // to the non-abstract app classes that extend it.
  explicit AbstractTypeImplementations(
      ConcurrentMap<const DexType*, std::vector<const DexClass*>>
          concrete_subtypes)
      : m_concrete_subtypes(std::move(concrete_subtypes)) {}

  bool all_implemented(const DexMethod* method) const {
    return *m_all_implemented
                .get_or_create_and_assert_equal(
                    method,
                    [&](const DexMethod* m) {
                      // Complete before the first lookup and never written
                      // again.
                      const auto* classes =
                          m_concrete_subtypes.get_unsafe(m->get_class());
                      // No non-abstract app class extends the method's
                      // class. This check assumes that no external class
                      // extends an app class. Relies on L10
                      // (specbreaker.md): no class missing from the input
                      // extends one either. So the method never runs.
                      if (classes == nullptr) {
                        return true;
                      }
                      return std::all_of(classes->begin(), classes->end(),
                                         [&](const DexClass* cls) {
                                           return implements_in_input(cls, m);
                                         });
                    })
                .first;
  }

 private:
  // Whether the nearest declaration of the method in the class or a
  // superclass is an app method with code that is not excluded from
  // optimization and overrides `method`. For a package-private `method`, it
  // also requires that declaration to be in the same package. For example,
  // `p.Impl` extends `p.Base`, and both declare a package-private `m()`. A
  // `q.QSub` that extends `p.Impl` and declares `m()` overrides neither, so
  // a call of `p.Base.m()` on a `q.QSub` runs `p.Impl.m()`. The package
  // check can also reject a real override. Suppose instead that
  // `p.Impl.m()` and `q.QSub.m()` are public. Then `q.QSub.m()` overrides
  // `p.Base.m()` through `p.Impl.m()`. The check still returns false because
  // the nearest declaration is in `q`. This is safe: the finder treats the
  // call as unknown code.
  static bool implements_in_input(const DexClass* cls,
                                  const DexMethod* method) {
    const auto* impl =
        find_class_chain_vmethod(cls, method->get_name(), method->get_proto());
    if (impl == nullptr || !method::is_optimizable(impl)) {
      return false;
    }
    return !is_package_private(method) ||
           type::same_package(impl->get_class(), method->get_class());
  }

  const ConcurrentMap<const DexType*, std::vector<const DexClass*>>
      m_concrete_subtypes;
  mutable InsertOnlyConcurrentMap<const DexMethod*, bool> m_all_implemented;
};

// For each instance field of a class, the instructions of its only
// constructor at or after which code may read the field before the
// constructor returns.
using Observations =
    UnorderedMap<DexField*, constant_propagation::ObservedFrom>;

/**
 * Finds, for each instance field of one class, the instructions of its
 * constructor at or after which code may read the field before the
 * constructor returns. A call is recorded for the fields its callees may
 * read. An escape of a part (check_this::ThisObjectAnalysis::Uses escapes), or
 * a call that may give a part to code this check does not follow, is recorded
 * for every field.
 */
class EarlyReadFinder {
 public:
  EarlyReadFinder(const DispatchTargets& dispatch_targets,
                  const AbstractTypeImplementations& impls,
                  const UnorderedSet<std::string>& allowlist_method_names,
                  const DexClass* ifield_cls,
                  bool relaxed_constructor_this_escape_check)
      : m_dispatch_targets(dispatch_targets),
        m_impls(impls),
        m_allowlist_method_names(allowlist_method_names),
        m_ifield_cls(ifield_cls),
        m_this_types(dispatch_targets.this_types()),
        m_relaxed_constructor_this_escape_check(
            relaxed_constructor_this_escape_check),
        m_return_summaries(dispatch_targets,
                           m_part_fields,
                           relaxed_constructor_this_escape_check) {}

  /**
   * Visits the methods that the invoke instruction may call. Returns false
   * only after observe_all(), not when the reads found cover every field:
   * until the next record(), further search cannot add a field.
   */
  bool visit_invoke(const check_this::ThisInvoke& invoke,
                    const DexMethod* caller) {
    const auto* insn = invoke.insn;
    if (!insn->has_method()) {
      // invoke-polymorphic and invoke-custom run unknown code, which can read
      // the fields of an object passed to it.
      return observe_all();
    }
    auto* insn_method = insn->get_method();
    auto* callee = resolve_method(insn_method, opcode_to_search(insn), caller);
    const bool direct_or_static = insn->opcode() == OPCODE_INVOKE_DIRECT ||
                                  insn->opcode() == OPCODE_INVOKE_STATIC;
    auto operands = invoke.operands;
    // The receiver, operand 0 of a call that has one, is not the object when
    // the object cannot be an instance of the receiver's type (see
    // may_be_receiver). That type is the class of the method the call
    // resolves to, or the class the call names when it does not resolve. ART
    // checks the receiver of a virtual or super call against the class of the
    // resolved method, and a direct call resolves only in the class it names.
    // Redex assumes that the receiver of an interface call implements the
    // interface (jvm_rules.md, "A value reaching `invoke-interface I`
    // implements `I`"). A superclass missing from the input does not rule
    // the object out as a receiver: may_be_receiver also counts the types that
    // the missing definition hides (see may_be_instance_of).
    const auto* resolved_cls =
        callee != nullptr ? callee->get_class() : insn_method->get_class();
    if (insn->invoke_has_receiver() &&
        !check_this::may_be_receiver(m_dispatch_targets, resolved_cls)) {
      operands[0] =
          check_this::remove_part(operands[0], check_this::Part::This);
    }
    if (std::none_of(operands.begin(), operands.end(),
                     check_this::may_be_part)) {
      return true;
    }
    if (direct_or_static) {
      if (callee != nullptr && method::is_optimizable(callee)) {
        return visit_method(callee, operands);
      }
      // Object() is empty, and Enum(String, int) only sets the fields `name`
      // and `ordinal` (jvm_rules.md, "Platform facts"), so neither reads a
      // field of the object or hands it to other code. IPCP's
      // DefinitelyAssignedIFields (ConstructorAccesses) uses the same
      // predicate and lets the object escape at every other constructor
      // Redex has no code for; keep the two in step.
      if (method::is_platform_ctor_only_initializing_own_fields(insn_method)) {
        return true;
      }
      // The call may give the object to code that Redex does not know: the
      // call did not resolve, or it resolves to an external or native method
      // or to one excluded from optimization, whose code at run time may
      // differ from the code Redex sees. Such code, like a superclass
      // constructor, may call a method that the object's class overrides or
      // hand the object to other code, so visit_method counts every field as
      // read. Guards B01: an external superclass constructor may call an app
      // override that reads a field before the subclass constructor stores it.
      return visit_method(callee, operands);
    }
    // Virtual, super and interface calls always have a receiver operand.
    bool args_may_be_this = std::any_of(operands.begin() + 1, operands.end(),
                                        check_this::may_be_part);
    // A callee that did not resolve makes visit_method count every field as
    // read: unknown code may read any field of the object. When an operand
    // other than the receiver may hold a part, as in `w.observe(this)`, the
    // receiver may be another object, so any override may run.
    return visit_dispatch_targets(insn, callee, operands,
                                  /* any_receiver */ args_may_be_this);
  }

  /**
   * Observes the instance fields of ifield_cls that the method reads,
   * directly or through its callees, when its parameters hold what `operands`
   * says, and some of them may hold a part. Returns false only after
   * observe_all(), not when the reads found cover every field: until the next
   * record(), further search
   * cannot add a field.
   */
  bool visit_method(const DexMethod* method,
                    const std::vector<check_this::PartsDomain>& operands) {
    // Visit a method again only when a parameter may hold more than before.
    std::vector<check_this::PartsDomain> visited_params;
    // Only the method's first visit since record() scans its field reads.
    const bool first_visit = m_visited.find(method) == m_visited.end();
    {
      auto& seen = m_visited[method];
      if (!mark_params(operands, &seen)) {
        return true;
      }
      visited_params = seen;
    }
    // A method excluded from optimization may run code other than the body
    // Redex sees, so it is as unknown as a method without code.
    if (method == nullptr || !method::is_optimizable(method)) {
      // Its code is unknown, so every field of ifield_cls counts as read.
      return observe_all();
    }
    auto invokes = find_invokes_on_this(method, visited_params);
    if (!invokes) {
      return observe_all();
    }
    // A name in the config exempts the methods so named only from the search
    // for field reads. Such a method may still receive the object, so it gets
    // every other check of any method: above, that Redex has code for it and
    // may optimize it, and that it lets no part escape (see Part); below,
    // that its calls that may receive a part are followed.
    // TODO: Switch to a proper interprocedural fixpoint analysis.
    const bool reads_exempt = unordered_any_of(
        m_allowlist_method_names, [&](const std::string& name) {
          return method->get_name()->str() == name;
        });
    // The scan records every read of a field of ifield_cls, whatever object
    // it reads, so the reads it finds in this method's own instructions do not
    // depend on which parts (see Part) the parameters may hold. Scanning the
    // method again with other parameters would find the same reads, so the
    // scan runs only on a method's first visit since record().
    if (first_visit && !reads_exempt) {
      for (const auto& mie : InstructionIterable(method->get_code()->cfg())) {
        auto* insn = mie.insn;
        if (opcode::is_an_iget(insn->opcode())) {
          // A read of a field of ifield_cls counts whatever object it reads
          // from: that object may be the one under construction.
          auto* field = resolve_field(insn->get_field(), FieldSearch::Instance);
          if (field != nullptr &&
              field->get_class() == m_ifield_cls->get_type()) {
            m_observed.insert(field);
          }
        }
      }
    }
    // This method lets no part escape: it stores no part to the heap outside
    // the fields of parts and throws none (see find_invokes_on_this). So of
    // the code it runs, only the calls that may receive a part can reach the
    // object.
    bool res = true;
    for (const auto& invoke : *invokes) {
      // Recursively check the methods that these calls may run.
      if (!visit_invoke(invoke, method)) {
        res = false;
        break;
      }
    }
    return res;
  }

  /**
   * Finds the instructions of the constructor at or after which code may read
   * each instance field of ifield_cls, see observations().
   */
  void visit_constructor(const DexMethod* ctor) {
    // A load of a field from a part (see Part) yields the parts that the
    // stores found so far put into that field. The check may find more such
    // stores later, as in a loop that loads the field before the store that
    // fills it. So it runs again until a run finds no new part in a field.
    // m_part_fields never removes a recorded (field, part) pair. The input has
    // finitely many fields, and Part has finitely many values, so eventually a
    // run adds no pair.
    // The check visits methods only while it follows a call in the
    // constructor, and record() clears the visited methods after each such
    // call, so each run starts with none. A method visited for one call can be
    // checked again for another call or on the next run.
    do {
      redex_assert(m_visited.empty() && m_dispatched_on_this.empty() &&
                   m_dispatched_on_any_receiver.empty());
      m_found_new_parts = false;
      m_observations.clear();
      check_constructor(ctor);
    } while (m_found_new_parts);
  }

  const Observations& observations() const { return m_observations; }

 private:
  void check_constructor(const DexMethod* ctor) {
    const auto& cfg = ctor->get_code()->cfg();
    check_this::ThisObjectAnalysis fixpoint(
        &cfg, ctor,
        check_this::get_param_parts(
            ctor, {check_this::PartsDomain(check_this::Part::This)},
            m_this_types),
        m_part_fields, m_relaxed_constructor_this_escape_check,
        m_return_summaries);
    fixpoint.run(check_this::ThisEnvironment());
    auto uses = fixpoint.collect_uses();
    record_new_parts(uses);
    // A store of a part into the heap outside the fields of parts, or a throw
    // of one, lets code that this check does not follow get the object and
    // read any field.
    for (const auto* insn : uses.escapes) {
      observe_all();
      record(insn);
    }
    // Only check on methods called with this object as arguments. They
    // include the superclass constructor and any constructor that gets
    // this as an argument: each can run code that reads this object's
    // fields.
    for (const auto& invoke : uses.invokes) {
      visit_invoke(invoke, ctor);
      record(invoke.insn);
    }
  }

  // Records which parts (see Part) a method may store into each field of a
  // part. When a field gains a part, record_new_parts asks for another run of
  // the constructor check. It also clears find_invokes_on_this's cache and
  // m_return_summaries, which depend on the part fields: a summary computed
  // earlier may miss a way to return the object. Only record_new_parts
  // changes the part fields or clears either cache. If an answer survives
  // into the next run, no field has gained a part since that answer was
  // cached. Clearing also keeps the result independent of the order in which
  // overrides are tried. The search over a call's overrides stops at the
  // first one that may return the object, so which other overrides get a
  // summary computed and cached depends on that order. Without the clear,
  // under one order a later query could reuse a cached summary that the new
  // facts made stale, while under another order it would compute that
  // summary fresh.
  // record_new_parts runs only after the analysis of a method, never while a
  // summary is being computed. When it clears the summaries,
  // ReturnSummaries::clear checks that no summary is in progress.
  void record_new_parts(const check_this::ThisObjectAnalysis::Uses& uses) {
    bool found_new_parts = false;
    for (const auto& [field, parts] : UnorderedIterable(uses.part_stores)) {
      auto& recorded = m_part_fields[field];
      if (!parts.leq(recorded)) {
        recorded.join_with(parts);
        found_new_parts = true;
      }
    }
    if (found_new_parts) {
      m_found_new_parts = true;
      m_invokes_on_this.clear();
      m_return_summaries.clear();
    }
  }

  /**
   * Whether a dispatching call to the method may run the method itself, or
   * code this check does not see. An abstract method has no code: a call to
   * it runs an override from the receiver's class chain, or a default
   * method. ART checks that the receiver of a virtual call is an instance of
   * the class that declares the resolved method, or of a subclass. When the
   * method is not external, that class is an app class. This check assumes
   * that no external class extends an app class. Relies on L10
   * (specbreaker.md): no type missing from the input extends one either. So
   * every receiver is an instance of a non-abstract app class. When
   * all_implemented holds, the override that such a receiver runs is an app
   * method with code, and DispatchTargets::for_each_other_target visits it. A
   * method of an interface may always run: the runtime may create an object
   * that implements the interface without an app class, such as a proxy or an
   * annotation instance, and its code is unseen. Nothing is known about an
   * unresolved or external method, nor about one excluded from
   * optimization, whose build-time code may differ from what runs.
   */
  bool may_run(const DexMethod* method) const {
    return method == nullptr || method->is_external() ||
           method->rstate.no_optimizations() || !is_abstract(method) ||
           is_interface(type_class(method->get_class())) ||
           !m_impls.all_implemented(method);
  }

  /**
   * Visits the methods that the invoke instruction may run, with operands
   * that hold what `operands` says: its callee, and the other methods that it
   * may dispatch to on an instance of ifield_cls or, when any_receiver is
   * set, on any receiver. The callee is skipped when the call dispatches and
   * the callee cannot run (see may_run). Returns false only after
   * observe_all(), not when the reads found cover every field: until the
   * next record(), further search cannot add a field.
   */
  bool visit_dispatch_targets(
      const IRInstruction* insn,
      const DexMethod* callee,
      const std::vector<check_this::PartsDomain>& operands,
      bool any_receiver) {
    // When may_run(callee) is false, a dispatching call runs only the other
    // targets below, never the callee. An invoke-super does not dispatch: it
    // runs its target alone, so visit_method treats an abstract target as
    // unknown code.
    const bool keep_going =
        (DispatchTargets::dispatches(insn) && !may_run(callee)) ||
        visit_method(callee, operands);
    // When visit_method returns false, observe_all() has already counted every
    // field as read, so the other targets cannot add a read, and their list
    // need not be built.
    if (!keep_going) {
      return false;
    }
    // The other targets depend only on the callee and on any_receiver. They
    // are enumerated again only when an operand may hold more than in every
    // earlier call for the callee since the last record(). Otherwise earlier
    // calls have visited each target with operands that hold at least as
    // much, or are still visiting them and stop early only once every field
    // counts as read.
    if (!DispatchTargets::dispatches(insn)) {
      return true;
    }
    auto& dispatched =
        any_receiver ? m_dispatched_on_any_receiver : m_dispatched_on_this;
    if (!mark_params(operands, &dispatched[callee])) {
      return true;
    }
    for (const auto* target : get_other_targets(insn, callee, any_receiver)) {
      if (!visit_method(target, operands)) {
        return false;
      }
    }
    return true;
  }

  /**
   * The other targets that insn, a dispatching call to the callee, may run (see
   * DispatchTargets::for_each_other_target). For a dispatching call they depend
   * only on the callee and any_receiver. Suppose `other` has type `Base` and
   * `Base.check` is an empty app method that Redex may optimize, so visiting it
   * adds no read and does not stop the search. In `other.check(this)`, `other`
   * can be any `Base`. It need not be the object under construction.
   * visit_invoke sets any_receiver because `this` is passed as an argument
   * other than the receiver. The list then includes every non-abstract override
   * of `Base.check` in the override graph. Each time record() records a call in
   * the constructor or a point where the object escapes, it forgets which
   * methods the finder visited, so a later call in the constructor can lead to
   * the same callee again. The finder therefore builds each list once and keeps
   * it.
   */
  const std::vector<const DexMethod*>& get_other_targets(
      const IRInstruction* insn, const DexMethod* callee, bool any_receiver) {
    auto& other_targets = any_receiver ? m_other_targets_on_any_receiver
                                       : m_other_targets_on_this;
    auto [it, inserted] = other_targets.try_emplace(callee);
    if (inserted) {
      m_dispatch_targets.for_each_other_target(
          insn, callee, any_receiver,
          [&](const DexMethod* target) { it->second.push_back(target); });
      // visit_dispatch_targets stops at the first target after which every
      // field counts as read (observe_all). The targets visited up to then may
      // have recorded which fields may hold a part (record_new_parts), and the
      // rest of the check uses those records. So the targets are sorted: the
      // override graph's order varies between runs.
      std::sort(it->second.begin(), it->second.end(), compare_dexmethods);
    }
    return it->second;
  }

  /**
   * Given the possible parts in `params` (see Part), returns the calls this
   * method makes that may receive a part. Returns std::nullopt instead if a
   * part may escape. A heap store outside the fields of parts could expose it
   * to code the check does not follow. If the method throws the part, a caller
   * could catch and store it.
   * record() clears the visited methods after each constructor instruction
   * it records, so the check may ask about a method many times; the answer is
   * cached per method and params. Caching is safe: the answer depends only on
   * the method, the class definitions Redex sees (external classes included),
   * params, m_part_fields and the summaries in m_return_summaries. Only
   * record_new_parts changes m_part_fields. When it adds a part to a field,
   * it clears this cache and m_return_summaries. Computing a return summary
   * never calls back into this function, so when this function queries
   * ReturnSummaries, no summary is in progress and each answer is final, not
   * a stand-in for an unfinished summary. ReturnSummaries keeps those finished
   * summaries and dispatch_returns_this answers until the next clear, so
   * asking again gives the same answer, and this function can reuse its
   * cached result until then.
   */
  std::optional<std::vector<check_this::ThisInvoke>> find_invokes_on_this(
      const DexMethod* method,
      const std::vector<check_this::PartsDomain>& params) {
    auto& answers = m_invokes_on_this[method];
    for (const auto& answer : answers) {
      if (answer.params == params) {
        return answer.invokes;
      }
    }
    redex_assert(method->get_code() != nullptr);
    const auto& cfg = method->get_code()->cfg();
    // This loop keeps the parts (see Part) that `params` gives each object
    // parameter. Unlike get_param_parts, it does not drop parts that a
    // parameter's declared type cannot hold. Keeping an extra part may add a
    // call to follow or a possible part stored in a field. It may also make a
    // use count as an escape, in which case every field counts as possibly
    // read.
    UnorderedMap<reg_t, check_this::PartsDomain> param_parts;
    size_t index = 0;
    for (const auto& mie : InstructionIterable(cfg.get_param_instructions())) {
      // collect_uses records one entry per call operand, and params combines
      // those entries over the calls that reach this method. For
      // invoke-static, Redex matches direct methods by name and prototype.
      // With separate compilation it can find a private instance method in a
      // superclass. That method loads a receiver before its arguments. The
      // static call supplies no receiver and cannot enter that body.
      // Joining the shifted entries cannot remove a possibility supplied
      // by a call that can enter this method. If only the static call
      // reaches the method, params has no entry for the last load. If
      // that load is an object load, use Part::Other, which marks the
      // register as holding no part of the object: no call that can enter
      // the body supplied a value for it.
      if (mie.insn->opcode() == IOPCODE_LOAD_PARAM_OBJECT) {
        param_parts.emplace(
            mie.insn->dest(),
            index < params.size()
                ? params[index]
                : check_this::PartsDomain(check_this::Part::Other));
      }
      ++index;
    }
    std::optional<std::vector<check_this::ThisInvoke>> invokes =
        std::vector<check_this::ThisInvoke>();
    check_this::ThisObjectAnalysis::Uses uses;
    if (check_this::receives_part(param_parts)) {
      check_this::ThisObjectAnalysis fixpoint(
          &cfg, method, std::move(param_parts), m_part_fields,
          m_relaxed_constructor_this_escape_check, m_return_summaries);
      fixpoint.run(check_this::ThisEnvironment());
      uses = fixpoint.collect_uses();
      if (uses.escapes.empty()) {
        invokes = std::move(uses.invokes);
      } else {
        invokes = std::nullopt;
      }
    }
    answers.push_back({params, invokes});
    // Record the new parts only after caching this answer: if
    // record_new_parts clears the cache, this answer goes too, since it was
    // computed without those parts.
    record_new_parts(uses);
    return invokes;
  }

  // Joins what each operand may hold into seen. Returns whether seen grew.
  static bool mark_params(const std::vector<check_this::PartsDomain>& params,
                          std::vector<check_this::PartsDomain>* seen) {
    bool grew = false;
    if (seen->size() < params.size()) {
      seen->resize(params.size(), check_this::PartsDomain::bottom());
    }
    for (size_t i = 0; i < params.size(); ++i) {
      if (!params[i].leq((*seen)[i])) {
        (*seen)[i].join_with(params[i]);
        grew = true;
      }
    }
    return grew;
  }

  bool observe_all() {
    m_observes_all = true;
    return false;
  }

  /**
   * Records insn for each field observed since the last record(), or for
   * every field after observe_all(). Then forgets the visited methods: a
   * method that this instruction reached may also run from a later one, and
   * its reads must be recorded there too. The caches of find_invokes_on_this
   * and get_other_targets stay: their answers do not depend on the
   * constructor instruction.
   */
  void record(const IRInstruction* insn) {
    for (auto* field : m_ifield_cls->get_ifields()) {
      if (m_observes_all || m_observed.contains(field)) {
        m_observations[field].push_back(insn);
      }
    }
    m_observed.clear();
    m_observes_all = false;
    m_visited.clear();
    m_dispatched_on_this.clear();
    m_dispatched_on_any_receiver.clear();
  }

  const DispatchTargets& m_dispatch_targets;
  const AbstractTypeImplementations& m_impls;
  const UnorderedSet<std::string>& m_allowlist_method_names;
  const DexClass* m_ifield_cls;
  // The types that the object under construction may be an instance of (see
  // DispatchTargets::this_types()).
  const ThisTypes& m_this_types;
  // Which parts each field of a part may hold (see PartFields), from every
  // store the check has found.
  check_this::PartFields m_part_fields;
  // Whether the check tracks parts in fields (see check_this::Part).
  const bool m_relaxed_constructor_this_escape_check;
  // Whether the check found a new part in a field.
  bool m_found_new_parts{false};
  // Per class: every summary depends on m_this_types and m_part_fields.
  check_this::ReturnSummaries m_return_summaries;
  // What find_invokes_on_this returned for a method when its parameters held
  // what `params` says.
  struct InvokesOnThis {
    std::vector<check_this::PartsDomain> params;
    std::optional<std::vector<check_this::ThisInvoke>> invokes;
  };
  // For each method, find_invokes_on_this's answers. Like the rest of the
  // finder, only one thread uses them: find_early_observations builds a
  // finder per class.
  UnorderedMap<const DexMethod*, std::vector<InvokesOnThis>> m_invokes_on_this;
  // For each visited method, what its parameters may hold over its visits.
  UnorderedMap<const DexMethod*, std::vector<check_this::PartsDomain>>
      m_visited;
  // For each callee whose other targets visit_dispatch_targets has enumerated
  // on an instance of ifield_cls or of its subclasses, what the operands it
  // enumerated them with may hold.
  UnorderedMap<const DexMethod*, std::vector<check_this::PartsDomain>>
      m_dispatched_on_this;
  // The same, for the other targets on any receiver.
  UnorderedMap<const DexMethod*, std::vector<check_this::PartsDomain>>
      m_dispatched_on_any_receiver;
  // For each callee, the list that get_other_targets built for calls on an
  // instance of ifield_cls or a subclass.
  UnorderedMap<const DexMethod*, std::vector<const DexMethod*>>
      m_other_targets_on_this;
  // The same, for calls on any receiver.
  UnorderedMap<const DexMethod*, std::vector<const DexMethod*>>
      m_other_targets_on_any_receiver;
  // The fields observed since the last record(). When m_observes_all is set,
  // every field counts as observed, whatever this set holds.
  UnorderedSet<const DexField*> m_observed;
  bool m_observes_all{false};
  Observations m_observations;
};

/**
 * Finds, for each ifield like x below, the constructor instructions at or
 * after which other code may read it; keeps_final_value_from checks whether
 * the field's final value covers every value such a read can see.
 *   class Foo {
 *     final int x;
 *     Foo() {
 *       bar();
 *       x = 1;
 *     }
 *     bar() {
 *       // x is zero here, we don't want FinalInline to make it take value 1.
 *       if (x == 1) { ... }
 *     }
 *   }
 * The same holds when bar() overrides a method that a superclass constructor
 * calls, including an external constructor such as Throwable's, which calls
 * fillInStackTrace().
 */
InsertOnlyConcurrentMap<DexField*, constant_propagation::ObservedFrom>
find_early_observations(const Scope& scope,
                        const UnorderedSet<std::string>& allowlist_method_names,
                        const method_override_graph::Graph& override_graph) {
  InsertOnlyConcurrentMap<DexField*, constant_propagation::ObservedFrom>
      observations;
  auto hierarchy = build_type_hierarchy(scope);
  std::vector<DexClass*> relevant_classes;
  for (auto* cls : scope) {
    if (cls->is_external()) {
      continue;
    }
    auto ctors = cls->get_ctors();
    if (ctors.size() != 1 || cls->get_ifields().empty()) {
      // We are not inlining ifields in multi-ctors class so can also ignore
      // them here.
      // Also no need to proceed if there is no ifields for a class.
      continue;
    }
    auto* ctor = ctors.front();
    auto* code = ctor->get_code();
    if (code != nullptr) {
      relevant_classes.push_back(cls);
    }
  }
  walk::parallel::classes(relevant_classes, [](DexClass* cls) {
    auto* ctor = cls->get_ctors().front();
    auto* code = ctor->get_code();
    code->cfg().calculate_exit_block();
  });
  if (relevant_classes.empty()) {
    return observations;
  }
  // For each app class that declares an abstract method, the non-abstract
  // app classes that extend it. `scope` holds the app classes, not the
  // external ones. Treating this list as every possible receiver's class
  // assumes that no external class extends the app class. Relies on L10
  // (specbreaker.md): no class missing from the input extends one either.
  ConcurrentMap<const DexType*, std::vector<const DexClass*>> concrete_subtypes;
  walk::parallel::classes(scope, [&](DexClass* cls) {
    if (is_interface(cls)) {
      return;
    }
    // The app classes in the superclass chain of cls, cls included, that
    // declare an abstract method.
    std::vector<const DexType*> classes_with_abstract_methods;
    for (const DexClass* c = cls; c != nullptr;) {
      if (!c->is_external() &&
          std::any_of(c->get_vmethods().begin(), c->get_vmethods().end(),
                      [](const DexMethod* m) { return is_abstract(m); })) {
        classes_with_abstract_methods.push_back(c->get_type());
      }
      const auto* super_type = c->get_super_class();
      c = super_type == nullptr ? nullptr : type_class(super_type);
    }
    if (!is_abstract(cls)) {
      for (const auto* type : classes_with_abstract_methods) {
        concrete_subtypes.update(
            type, [&](const DexType*, std::vector<const DexClass*>& classes,
                      bool) { classes.push_back(cls); });
      }
    }
  });
  AbstractTypeImplementations impls(std::move(concrete_subtypes));
  const bool relaxed_constructor_this_escape_check =
      g_redex->relaxed_constructor_this_escape_check;
  walk::parallel::classes(
      relevant_classes,
      [&observations, &override_graph, &hierarchy, &impls,
       &allowlist_method_names,
       relaxed_constructor_this_escape_check](DexClass* cls) {
        auto* ctor = cls->get_ctors().front();
        auto* code = ctor->get_code();
        always_assert(code != nullptr);
        DispatchTargets dispatch_targets(override_graph, hierarchy, cls);
        EarlyReadFinder finder(dispatch_targets, impls, allowlist_method_names,
                               cls, relaxed_constructor_this_escape_check);
        finder.visit_constructor(ctor);
        for (const auto& [field, insns] :
             UnorderedIterable(finder.observations())) {
          observations.emplace(field, insns);
        }
      });
  return observations;
}

} // namespace

namespace constant_propagation {

UnorderedSet<const DexField*> gather_ifields_written_only_by_constructors(
    const Scope& scope, const method::MethodHandlePins& method_handle_pins) {
  UnorderedSet<DexField*> ifields_candidates;
  walk::fields(scope, [&](DexField* field) {
    // Collect instance field candidates that are non external, and can be
    // deleted. Code in a class that is not part of the app may get or put a
    // field that a method handle names, as through reflection, whether code, a
    // static field value or an annotation holds the handle.
    if (is_static(field) || !method_handle_pins.can_delete(field) ||
        is_volatile(field)) {
      return;
    }
    ifields_candidates.emplace(field);
  });

  InsertOnlyConcurrentSet<DexField*> invalid_candidates;
  walk::parallel::code(scope, [&](DexMethod* method, IRCode& code) {
    // Remove candidate field if it was written in code other than its class'
    // init function, or in an init function excluded from optimization.
    cfg_adapter::iterate_with_iterator(&code, [&](const IRList::iterator& it) {
      auto* insn = it->insn;
      auto op = insn->opcode();
      if (opcode::is_an_iput(op)) {
        auto* field = resolve_field(insn->get_field(), FieldSearch::Instance);
        if (field == nullptr) {
          return cfg_adapter::LOOP_CONTINUE;
        }
        if (method::is_init(method) &&
            method->get_class() == field->get_class()) {
          // See `ConstructorAccesses` on constructors excluded from
          // optimization.
          if (method->rstate.no_optimizations()) {
            invalid_candidates.insert(field);
          }
          return cfg_adapter::LOOP_CONTINUE;
        }
        // We assert that final fields are not modified outside of <init>
        // methods. javac seems to enforce this, but it's unclear if the JVM
        // spec actually forbids that. Doing the check here simplifies the
        // constant propagation analysis later -- we can determine the
        // values of these fields without analyzing any methods invoked from
        // the <init> methods.
        always_assert_log(!is_final(field),
                          "FinalInlinePassV2: encountered one final instance "
                          "field been changed outside of its class's <init> "
                          "file, for temporary solution set "
                          "\"inline_instance_field\" in \"FinalInlinePassV2\" "
                          "to be false. Field: %s",
                          SHOW(field));
        invalid_candidates.insert(field);
      }
      return cfg_adapter::LOOP_CONTINUE;
    });
  });
  UnorderedSet<const DexField*> written_only_by_constructors;
  for (DexField* field : UnorderedIterable(ifields_candidates)) {
    if (invalid_candidates.count(field) == 0u) {
      written_only_by_constructors.emplace(field);
    }
  }
  return written_only_by_constructors;
}

UnorderedSet<const DexField*> gather_constructor_only_ifields(
    const Scope& scope,
    const local_pointers::ConstructorAccessesMap& constructor_accesses,
    const method::MethodHandlePins& method_handle_pins) {
  auto constructor_only_ifields =
      gather_ifields_written_only_by_constructors(scope, method_handle_pins);
  ConcurrentSet<const DexField*> stored_on_other_objects;
  walk::parallel::code(scope, [&](DexMethod* method, IRCode& code) {
    if (!method::is_init(method) || method->rstate.no_optimizations()) {
      return;
    }
    // Remove candidate field if its class's init function writes it to an
    // object other than the one it initializes.
    const local_pointers::ConstructorAccesses* accesses = nullptr;
    for (const auto& mie : cfg::InstructionIterable(code.cfg())) {
      auto* insn = mie.insn;
      if (!opcode::is_an_iput(insn->opcode())) {
        continue;
      }
      auto* field = resolve_field(insn->get_field(), FieldSearch::Instance);
      if (field == nullptr || field->get_class() != method->get_class() ||
          constructor_only_ifields.count(field) == 0u) {
        continue;
      }
      if (accesses == nullptr) {
        auto it = constructor_accesses.find(method);
        always_assert_log(it != constructor_accesses.end(),
                          "Unanalyzed constructor %s", SHOW(method));
        accesses = it->second.get();
      }
      // `ConstructorAccesses` records every access to a resolved field of
      // the constructor's class, so it knows this store.
      auto access = accesses->field_accesses().find(insn);
      always_assert_log(access != accesses->field_accesses().end(),
                        "Unclassified store to an own field in %s: %s",
                        SHOW(method), SHOW(insn));
      if (access->second.receiver != local_pointers::Receiver::This) {
        stored_on_other_objects.insert(field);
      }
    }
  });
  for (const auto* field : UnorderedIterable(stored_on_other_objects)) {
    constructor_only_ifields.erase(field);
  }
  return constructor_only_ifields;
}

UnorderedSet<const DexType*> gather_classes_with_skipped_constructors(
    const Scope& scope) {
  ConcurrentSet<const DexType*> skipped;
  walk::parallel::code(scope, [&](DexMethod* method, IRCode& code) {
    const auto& cfg = code.cfg();
    const auto* this_param =
        method::is_init(method) ? cfg.get_first_param_instruction() : nullptr;
    const auto is_object = [&](const IRInstruction* insn) {
      return insn == this_param || opcode::is_new_instance(insn->opcode());
    };
    auto ii = InstructionIterable(cfg);
    if (this_param == nullptr &&
        std::none_of(ii.begin(), ii.end(),
                     [&](auto& mie) { return is_object(mie.insn); })) {
      return;
    }
    live_range::MoveAwareChains chains(cfg, /* ignore_unreachable */ false,
                                       is_object);
    const auto def_use_chains = chains.get_def_use_chains();
    for (const auto& [def, uses] : UnorderedIterable(def_use_chains)) {
      // The first class the call may skip: the new object's own class, or
      // inside a constructor, the superclass of the class it constructs.
      const auto* first_skipped =
          def == this_param ? type_class(method->get_class())->get_super_class()
                            : def->get_type();
      for (const auto& use : UnorderedIterable(uses)) {
        if (!opcode::is_invoke_direct(use.insn->opcode()) ||
            use.src_index != 0 || !method::is_init(use.insn->get_method())) {
          continue;
        }
        const auto* resolved =
            resolve_method(use.insn->get_method(), MethodSearch::Direct);
        const auto* called =
            resolved == nullptr ? nullptr : resolved->get_class();
        if (def == this_param && called == method->get_class()) {
          continue;
        }
        for (const auto* cls = type_class(first_skipped);
             cls != nullptr && cls->get_type() != called &&
             cls->get_type() != type::java_lang_Object() && !cls->is_external();
             cls = type_class(cls->get_super_class())) {
          skipped.insert(cls->get_type());
        }
      }
    }
  });
  UnorderedSet<const DexType*> res;
  insert_unordered_iterable(res, skipped);
  return res;
}

InferableIfields gather_inferable_ifields(
    const Scope& scope,
    const UnorderedSet<const DexField*>& candidate_ifields,
    const UnorderedSet<std::string>& allowlist_method_names,
    const method_override_graph::Graph& method_override_graph) {
  InferableIfields inferable;
  walk::fields(scope, [&](DexField* field) {
    if (candidate_ifields.count(field) == 0u) {
      return;
    }
    DexClass* field_cls = type_class(field->get_class());
    if (!is_final(field) && field_cls != nullptr &&
        field_cls->get_ctors().size() > 1) {
      // Class with multiple constructors, ignore it now.
      return;
    }
    inferable.fields.emplace(field);
  });
  auto observations = find_early_observations(scope, allowlist_method_names,
                                              method_override_graph);
  for (const auto& [field, insns] : UnorderedIterable(observations)) {
    if (inferable.fields.count(field) != 0u) {
      inferable.observed_from.emplace(field, insns);
    }
  }
  return inferable;
}

EligibleIfields gather_safely_inferable_ifield_candidates(
    const Scope& scope,
    const UnorderedSet<const DexField*>& candidate_ifields,
    const UnorderedSet<std::string>& allowlist_method_names,
    const method_override_graph::Graph& method_override_graph) {
  auto inferable = gather_inferable_ifields(
      scope, candidate_ifields, allowlist_method_names, method_override_graph);
  for (const auto& [field, _] : UnorderedIterable(inferable.observed_from)) {
    inferable.fields.erase(field);
  }
  return std::move(inferable.fields);
}

bool keeps_final_value_from(const cfg::ControlFlowGraph& cfg,
                            const intraprocedural::FixpointIterator& intra_cp,
                            const DexField* field,
                            const ObservedFrom& observed_from,
                            const ConstantValue& final_value) {
  // Blocks in after_observation may run after an observation, so they are
  // checked from their entry. A loop can put a block that holds an
  // observation there too. Any other block that holds an observation is
  // checked from its first one, kept in first_observation. Other blocks are
  // not checked.
  UnorderedSet<cfg::Block*> after_observation;
  UnorderedMap<cfg::Block*, const IRInstruction*> first_observation;
  std::queue<cfg::Block*> work_queue;
  const auto enter = [&](cfg::Block* block) {
    if (after_observation.insert(block).second) {
      work_queue.push(block);
    }
  };
  UnorderedSet<const IRInstruction*> observations(observed_from.begin(),
                                                  observed_from.end());
  // In bytecode, the class's only constructor may call itself on this
  // object. Such a call needs no special case here: find_early_observations
  // records it for every field that code may read during the nested run.
  for (auto* block : cfg.blocks()) {
    for (const auto& mie : InstructionIterable(block)) {
      if (observations.contains(mie.insn)) {
        first_observation.emplace(block, mie.insn);
        for (auto* edge : block->succs()) {
          enter(edge->target());
        }
      }
    }
  }
  while (!work_queue.empty()) {
    auto* block = work_queue.front();
    work_queue.pop();
    for (auto* edge : block->succs()) {
      enter(edge->target());
    }
  }
  for (auto* block : cfg.blocks()) {
    const IRInstruction* first = nullptr;
    if (!after_observation.contains(block)) {
      auto it = first_observation.find(block);
      if (it == first_observation.end()) {
        continue;
      }
      first = it->second;
    }
    auto env = intra_cp.get_entry_state_at(block);
    auto last_insn = block->get_last_insn();
    bool checking = first == nullptr;
    for (const auto& mie : InstructionIterable(block)) {
      checking = checking || mie.insn == first;
      // A caller takes every read of the field to return a value that
      // final_value allows, so each checked point may hold only such values.
      // They need not be equal: a nonzero final_value allows a point with 7.
      if (checking &&
          !env.get_field_environment().get(field).leq(final_value)) {
        return false;
      }
      intra_cp.analyze_instruction(mie.insn, &env, mie.insn == last_insn->insn);
    }
  }
  return true;
}

} // namespace constant_propagation
