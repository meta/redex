/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "OptimizeEnumsAnalysis.h"

#include "BaseIRAnalyzer.h"
#include "ConstantEnvironment.h"
#include "Debug.h"
#include "EnumClinitAnalysis.h"
#include "IRCode.h"
#include "LiveRange.h"
#include "MatchFlow.h"
#include "MethodUtil.h"
#include "Resolver.h"

#include <sparta/WeakTopologicalOrdering.h>

using namespace sparta;

namespace {

void analyze_move(const IRInstruction* insn, ConstantEnvironment* env) {
  always_assert(opcode::is_a_move(insn->opcode()));

  auto src = insn->src(0);
  auto dst = insn->dest();

  auto cst = env->get<SignedConstantDomain>(src).get_constant();
  if (!cst) {
    env->set(dst, ConstantValue::top());
  } else {
    env->set(dst, SignedConstantDomain(*cst));
  }
}

} // namespace

namespace optimize_enums {

namespace impl {

class Analyzer final : public ir_analyzer::BaseIRAnalyzer<ConstantEnvironment> {

 public:
  Analyzer(const cfg::ControlFlowGraph& cfg,
           const UnorderedMap<const DexMethod*, uint32_t>& ctor_to_arg_ordinal,
           const DexClass* cls)
      : ir_analyzer::BaseIRAnalyzer<ConstantEnvironment>(cfg),
        m_ctor_to_arg_ordinal(ctor_to_arg_ordinal),
        m_current_enum(cls) {
    MonotonicFixpointIterator::run(ConstantEnvironment::top());
  }

  bool had_unknown_ordinal_arg() const { return m_had_unknown_ordinal_arg; }

  void analyze_instruction(const IRInstruction* insn,
                           ConstantEnvironment* env) const override {
    auto op = insn->opcode();

    auto default_case = [&]() {
      if (insn->has_dest()) {
        env->set(insn->dest(), ConstantValue::top());
        if (insn->dest_is_wide()) {
          env->set(insn->dest() + 1, ConstantValue::top());
        }
      } else if (insn->has_move_result_any()) {
        env->set(RESULT_REGISTER, ConstantValue::top());
      }
    };

    switch (op) {
    case IOPCODE_LOAD_PARAM:
    case IOPCODE_LOAD_PARAM_WIDE:
    case IOPCODE_LOAD_PARAM_OBJECT: {
      not_reached_log("<clinit> is static and doesn't take any arguments");
    }

    case OPCODE_CONST:
    case OPCODE_CONST_WIDE: {
      // Keep track of the actual ordinals.
      env->set(insn->dest(), SignedConstantDomain(insn->get_literal()));
      break;
    }

    case OPCODE_MOVE:
    case OPCODE_MOVE_OBJECT:
    case OPCODE_MOVE_WIDE: {
      analyze_move(insn, env);
      break;
    }

    case OPCODE_SPUT_OBJECT: {
      auto* field = resolve_field(insn->get_field(), FieldSearch::Static);
      if (field == nullptr) {
        default_case();
        break;
      }

      // Get the ordinal associated with the register that holds the instance.
      if (field->get_type() == m_current_enum->get_type()) {
        env->set(field, env->get<SignedConstantDomain>(insn->src(0)));
      }
      break;
    }

    case OPCODE_INVOKE_DIRECT: {
      auto* invoked = resolve_method(insn->get_method(), MethodSearch::Direct);
      if (invoked == nullptr) {
        default_case();
        break;
      }

      if (method::is_init(invoked) &&
          invoked->get_class() == m_current_enum->get_type()) {
        // We keep track of the ordinal value of the newly created instance
        // in the register that holds the instance.
        //
        // For example:
        //
        //  CONST <v_ordinal>, <literal> // Here we set <v_ordinal> to hold
        //                               // the literal
        //  ...
        //  INVOKE_DIRECT <v_enum>, ..., <v_ordinal>, ...  // Here we set
        //    // <v_enum> to hold the literal.
        auto arg = m_ctor_to_arg_ordinal.at(invoked);
        auto src = insn->src(arg);
        auto cst = env->get<SignedConstantDomain>(src).get_constant();

        // The ordinal argument may not be a known constant if a prior pass
        // (or non-standard bytecode) flowed a non-literal value into it. In
        // that case, leave the enum-instance register as top; the downstream
        // collect_ordinals() bails out for the whole class when any ordinal
        // can't be determined. Record the cause so callers can attribute the
        // degradation in pass metrics.
        if (cst) {
          env->set(insn->src(0), SignedConstantDomain(*cst));
        } else {
          env->set(insn->src(0), ConstantValue::top());
          m_had_unknown_ordinal_arg = true;
        }
      }
      break;
    }

    default: {
      default_case();
      break;
    }
    }
  }

 private:
  const UnorderedMap<const DexMethod*, uint32_t> m_ctor_to_arg_ordinal;
  const DexClass* m_current_enum;
  mutable bool m_had_unknown_ordinal_arg{false};
};

} // namespace impl

OptimizeEnumsAnalysis::~OptimizeEnumsAnalysis() {}

OptimizeEnumsAnalysis::OptimizeEnumsAnalysis(
    const DexClass* enum_cls,
    const UnorderedMap<const DexMethod*, uint32_t>& ctor_to_arg_ordinal)
    : m_cls(enum_cls) {
  auto* clinit = m_cls->get_clinit();
  always_assert(clinit && clinit->get_code());
  auto& clinit_cfg = clinit->get_code()->cfg();

  clinit_cfg.calculate_exit_block();
  m_analyzer = std::make_unique<impl::Analyzer>(clinit_cfg, ctor_to_arg_ordinal,
                                                enum_cls);
}

/**
 * Collect ordinals for all the enum fields, if all of them can be
 * statically determined. Otherwise, none.
 */
bool OptimizeEnumsAnalysis::collect_ordinals(
    UnorderedMap<DexField*, size_t>& enum_field_to_ordinal) {
  auto& clinit_cfg = m_cls->get_clinit()->get_code()->cfg();
  const auto& env = m_analyzer->get_exit_state_at(clinit_cfg.exit_block());

  // There may be static fields of the enum type that are not the
  // enum variants, but simply aliases. These don't have unique
  // ordinals to worry about and won't have the ENUM access flag.
  bool are_all_ordinals_determined = true;
  for (DexField* sfield : m_cls->get_sfields()) {
    if (sfield->get_type() != m_cls->get_type() ||
        !check_required_access_flags(optimize_enums::enum_field_access(),
                                     sfield->get_access())) {
      continue;
    }

    auto cst = env.get<SignedConstantDomain>(sfield).get_constant();
    if (!cst) {
      are_all_ordinals_determined = false;
      break;
    }

    enum_field_to_ordinal[sfield] = *cst;
  }

  // If not all ordinals were properly determined, cleanup.
  if (!are_all_ordinals_determined) {
    for (DexField* sfield : m_cls->get_sfields()) {
      enum_field_to_ordinal.erase(sfield);
    }
    return false;
  }
  return true;
}

bool OptimizeEnumsAnalysis::had_unknown_ordinal_arg() const {
  return m_analyzer->had_unknown_ordinal_arg();
}

EnumCtors analyze_enum_ctors(const DexClass* cls) {
  const auto* java_enum_ctor = method::java_lang_Enum_ctor();
  EnumCtors result;
  std::vector<CtorDelegation> delegations;
  UnorderedMap<const DexMethod*, size_t> ctor_to_delegation;
  { // The call might be to `Enum.<init>(String;I)` or to a different
    // constructor of the same class. A direct search looks only in the class
    // the call names, so a call it resolves names that very definition, and
    // the delegate of every call found is one of these two.
    mf::flow_t f;
    auto inv = f.insn(m::invoke_direct_(m::has_method(m::resolve_method(
        MethodSearch::Direct,
        m::equals(java_enum_ctor) ||
            m::is_constructor<DexMethod>() &&
                m::member_of<DexMethod>(m::equals(cls->get_type()))))));

    for (const auto& ctor : cls->get_ctors()) {
      auto* code = ctor->get_code();
      if (code == nullptr) {
        result.result = CtorAnalysisResult::CtorNoCode;
        return result;
      }
      auto& cfg = code->cfg();
      auto res = f.find(cfg, inv);
      auto* call = res.matching(inv).unique();
      if (call == nullptr) {
        result.result = CtorAnalysisResult::NonUniqueDelegate;
        return result;
      }
      const auto param_indices = get_load_param_map(cfg);
      const auto use_defs =
          live_range::MoveAwareChains(cfg).get_use_def_chains();
      CtorDelegation delegation{
          ctor, call, call->get_method()->as_def(), {}, {}};
      for (src_index_t src = 0; src < call->srcs_size(); ++src) {
        const auto* def = live_range::get_single_def(use_defs, call, src);
        auto it =
            def == nullptr ? param_indices.end() : param_indices.find(def);
        delegation.src_defs.push_back(def);
        delegation.src_params.push_back(it == param_indices.end()
                                            ? std::nullopt
                                            : std::optional(it->second));
      }
      // A call on any other instance, such as a fresh one, does not initialize
      // the instance under construction.
      if (delegation.src_params.empty() || delegation.src_params[0] != 0) {
        result.result = CtorAnalysisResult::NonUniqueDelegate;
        return result;
      }
      ctor_to_delegation.emplace(ctor, delegations.size());
      delegations.push_back(std::move(delegation));
    }
  }

  // Order the delegations in a weak topological order of the graph whose
  // edges go from each delegate to the constructors delegating to it. A root
  // (null) leads to `Enum.<init>` and to every constructor, so that the order
  // reaches each of them. A strongly connected component is a cycle of
  // constructors that delegate to each other, which only hand-written
  // bytecode has.
  std::vector<const DexMethod*> roots{java_enum_ctor};
  UnorderedMap<const DexMethod*, std::vector<const DexMethod*>> delegators;
  for (const auto& d : delegations) {
    always_assert_log(d.delegate == java_enum_ctor ||
                          ctor_to_delegation.count(d.delegate) != 0,
                      "Delegate %s of %s is neither Enum.<init> nor a "
                      "constructor of its class",
                      SHOW(d.delegate), SHOW(d.ctor));
    roots.push_back(d.ctor);
    delegators[d.delegate].push_back(d.ctor);
  }
  sparta::WeakTopologicalOrdering<const DexMethod*> wto(
      nullptr, [&](const DexMethod* const& method) {
        if (method == nullptr) {
          return roots;
        }
        auto it = delegators.find(method);
        return it == delegators.end() ? std::vector<const DexMethod*>()
                                      : it->second;
      });
  for (const auto& component : wto) {
    if (component.is_scc()) {
      result.result = CtorAnalysisResult::DelegationCycle;
      result.ordered.clear();
      return result;
    }
    auto it = ctor_to_delegation.find(component.head_node());
    if (it != ctor_to_delegation.end()) {
      result.ordered.push_back(std::move(delegations.at(it->second)));
    }
  }
  return result;
}

std::optional<UnorderedMap<const DexMethod*, uint32_t>> find_ordinal_params(
    const EnumCtors& ctors) {
  always_assert(ctors.result == CtorAnalysisResult::Success);
  UnorderedMap<const DexMethod*, uint32_t> ctor_to_arg_ordinal;
  // Ordinal represents the third argument.
  // details: https://developer.android.com/reference/java/lang/Enum.html
  ctor_to_arg_ordinal[method::java_lang_Enum_ctor()] = 2;
  for (const auto& d : ctors.ordered) {
    const auto delegate_ordinal = ctor_to_arg_ordinal.at(d.delegate);
    if (delegate_ordinal >= d.src_params.size() ||
        !d.src_params[delegate_ordinal]) {
      // No unique parameter flows into the ordinal argument.
      return std::nullopt;
    }
    ctor_to_arg_ordinal[d.ctor] = *d.src_params[delegate_ordinal];
  }
  return ctor_to_arg_ordinal;
}

} // namespace optimize_enums
