/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "WrappedPrimitives.h"

#include <inttypes.h>
#include <optional>
#include <vector>

#include "CFGMutation.h"
#include "ConstantEnvironment.h"
#include "ConstantPropagationAnalysis.h"
#include "ConstantPropagationWholeProgramState.h"
#include "Debug.h"
#include "DeterministicContainers.h"
#include "Lazy.h"
#include "LiveRange.h"
#include "MethodUtil.h"
#include "RedexContext.h"
#include "Show.h"
#include "Trace.h"
#include "TypeSystem.h"

namespace wrapped_primitives {
static std::unique_ptr<WrappedPrimitives> s_instance{nullptr};
WrappedPrimitives* get_instance() { return s_instance.get(); }

void initialize(const std::vector<Spec>& wrapper_specs) {
  s_instance.reset(new WrappedPrimitives(wrapper_specs));
  // In tests, we create and destroy g_redex repeatedly. So we need to reset
  // the singleton.
  g_redex->add_destruction_task([]() { s_instance.reset(nullptr); });
}

void WrappedPrimitives::mark_roots() {
  for (auto& spec : m_wrapper_specs) {
    for (auto&& [from, to] : spec.allowed_invokes) {
      auto* def = to->as_def();
      if (def != nullptr && def->rstate.can_delete()) {
        TRACE(WP, 2, "Setting %s as root", SHOW(def));
        m_marked_root_methods.emplace(def, def->rstate.save_keep());
        def->rstate.set_root();
        auto* cls = type_class(def->get_class());
        if (cls->rstate.can_delete()) {
          TRACE(WP, 2, "Setting %s as root", SHOW(cls));
          m_marked_root_classes.emplace(cls, cls->rstate.save_keep());
          cls->rstate.set_root();
        }
      }
    }
    for (auto& method : spec.wrapper_type_constructors()) {
      if (!method->rstate.dont_inline()) {
        method->rstate.set_dont_inline();
        TRACE(WP, 2, "Disallowing inlining for %s", SHOW(method));
      }
    }
  }
}

void WrappedPrimitives::unmark_roots() {
  for (const auto& [def, saved] : UnorderedIterable(m_marked_root_methods)) {
    TRACE(WP, 2, "Unsetting %s as root", SHOW(def));
    def->rstate.restore_keep(saved);
  }
  for (const auto& [cls, saved] : UnorderedIterable(m_marked_root_classes)) {
    TRACE(WP, 2, "Unsetting %s as root", SHOW(cls));
    cls->rstate.restore_keep(saved);
  }
}

namespace {
bool contains_relevant_invoke(
    const UnorderedSet<const DexMethodRef*>& wrapped_apis, DexMethod* method) {
  if (wrapped_apis.empty()) {
    return false;
  }
  auto& cfg = method->get_code()->cfg();
  auto iterable = cfg::InstructionIterable(cfg);
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    IRInstruction* insn = it->insn;
    if (insn->has_method() && wrapped_apis.count(insn->get_method()) > 0) {
      return true;
    }
  }
  return false;
}

// Checks if the value is a known ObjectWithImmutAttr with a single known
// attribute value. Makes assumptions that there is only 1, as is consistent
// with the other assumptions in the pass.
std::optional<std::pair<const DexType*, int64_t>>
extract_object_with_attr_value(const ConstantValue& value) {
  auto obj_or_none = value.maybe_get<ObjectWithImmutAttrDomain>();
  if (obj_or_none != std::nullopt &&
      obj_or_none->get_constant() != std::nullopt) {
    auto object = *obj_or_none->get_constant();
    auto signed_value =
        only(object.attributes).value.maybe_get<SignedConstantDomain>();
    if (signed_value && signed_value.value().get_constant() != std::nullopt) {
      auto primitive_value = *signed_value.value().get_constant();
      return std::pair<const DexType*, int64_t>(object.type, primitive_value);
    } else {
      TRACE(WP, 2, "  No SignedConstantDomain value");
    }
  } else {
    TRACE(WP, 2, "  Not a known ObjectWithImmutAttrDomain");
  }

  return std::nullopt;
}

// An argument of a call that its primitive twin takes unboxed, and where its
// literal comes from: the argument's known value at the call, or else one
// known value per definition that reaches the call.
struct Unboxing {
  src_index_t src_index;
  bool is_wide;
  std::optional<int64_t> literal;
  std::vector<KnownDef> defs;
};

bool needs_cast(const TypeSystem& type_system,
                DexMethodRef* from_ref,
                DexMethodRef* to_ref) {
  auto* from = from_ref->get_class();
  auto* to = to_ref->get_class();
  if (from == to) {
    return false;
  }
  if (is_interface(type_class(from))) {
    auto supers = type_system.get_all_super_interfaces(from);
    return supers.count(to) == 0;
  } else {
    if (is_interface(type_class(to))) {
      return !type_system.implements(from, to);
    } else {
      return !type_system.is_subtype(to, from);
    }
  }
}

// For definitions of a wrapper type that flow into an invoke, makes sure they
// are all known ObjectWithImmutAttr instances and they agree on the type of
// the object. Empty return value will signal an invalid state that should not
// be transformed.
template <typename T>
std::vector<KnownDef> validate_known_defs(
    const UnorderedMap<IRInstruction*, KnownDef>& known_defs,
    const T& actual_defs) {
  std::vector<KnownDef> known_vec;
  UnorderedSet<const DexType*> type_set;
  for (auto& d : actual_defs) {
    auto is_known_search = known_defs.find(d);
    if (is_known_search != known_defs.end()) {
      auto& kd = is_known_search->second;
      known_vec.push_back(kd);
      type_set.emplace(kd.wrapper_type);
    }
  }
  if (known_vec.size() == actual_defs.size() && type_set.size() == 1) {
    return known_vec;
  } else {
    // Return empty to signal that validation did not pass.
    return {};
  }
}
} // namespace

void WrappedPrimitives::build_primitive_twins() {
  for (const auto& spec : m_wrapper_specs) {
    for (auto&& [from, to] : spec.allowed_invokes) {
      auto [it, emplaced] =
          m_primitive_twins.emplace(from, PrimitiveTwin{to, {}});
      auto& twin = it->second;
      if (!emplaced) {
        always_assert_log(twin.method == to,
                          "%s has two primitive twins: %s and %s", SHOW(from),
                          SHOW(twin.method), SHOW(to));
        continue;
      }
      const auto* from_args = from->get_proto()->get_args();
      const auto* to_args = to->get_proto()->get_args();
      always_assert_log(from_args->size() == to_args->size(),
                        "%s and its primitive twin %s take different numbers "
                        "of arguments",
                        SHOW(from), SHOW(to));
      always_assert_log(from->get_proto()->get_rtype() ==
                            to->get_proto()->get_rtype(),
                        "%s and its primitive twin %s return different types",
                        SHOW(from), SHOW(to));
      for (size_t i = 0; i < from_args->size(); i++) {
        const auto* from_type = from_args->at(i);
        const auto* to_type = to_args->at(i);
        if (from_type == to_type) {
          continue;
        }
        auto search = m_type_to_spec.find(const_cast<DexType*>(from_type));
        always_assert_log(
            search != m_type_to_spec.end() &&
                search->second.primitive == to_type,
            "Argument %zu of %s is %s, which its primitive twin %s does not "
            "unbox but replaces with %s",
            i, SHOW(from), SHOW(from_type), SHOW(to), SHOW(to_type));
        twin.unboxed_args.push_back({i, from_type, to_type});
      }
      always_assert_log(!twin.unboxed_args.empty(),
                        "%s and its primitive twin %s take the same arguments",
                        SHOW(from), SHOW(to));
    }
  }
}

void WrappedPrimitives::increment_consts() { m_consts_inserted++; }

void WrappedPrimitives::increment_casts() { m_casts_inserted++; }

// The initial phase of analyzing a method; for a known ObjectWithImmutAttr
// instance that an sget-object loads, keep track of the
// move-result-pseudo-object that writes it to a register and the primitive
// value that is stored. Computing this up front can make subsequent
// transformations easier.
UnorderedMap<IRInstruction*, KnownDef>
WrappedPrimitives::build_known_definitions(
    const cp::intraprocedural::FixpointIterator& intra_cp,
    cfg::ControlFlowGraph& cfg) {
  UnorderedMap<IRInstruction*, KnownDef> known_defs;
  for (const auto& block : cfg.blocks()) {
    auto env = intra_cp.get_entry_state_at(block);
    // This block is unreachable
    if (env.is_bottom()) {
      continue;
    }
    auto last_insn = block->get_last_insn();
    auto ii = InstructionIterable(block);
    for (auto it = ii.begin(); it != ii.end(); it++) {
      auto* insn = it->insn;
      intra_cp.analyze_instruction(insn, &env, insn == last_insn->insn);
      if (insn->opcode() != IOPCODE_MOVE_RESULT_PSEUDO_OBJECT) {
        continue;
      }
      auto cfg_it = block->to_cfg_instruction_iterator(it);
      auto primary_it = cfg.primary_instruction_of_move_result(cfg_it);
      always_assert(!primary_it.is_end());
      if (primary_it->insn->opcode() != OPCODE_SGET_OBJECT) {
        continue;
      }
      auto* primary_insn = primary_it->insn;
      auto search = m_type_to_spec.find(primary_insn->get_field()->get_type());
      if (search != m_type_to_spec.end()) {
        const auto& reg_env = env.get_register_environment();
        auto dest_reg = insn->dest();
        const auto& value = reg_env.get(dest_reg);
        auto maybe_pair = extract_object_with_attr_value(value);
        if (maybe_pair != std::nullopt) {
          // Keyed by the register write, so that the definitions
          // `live_range::Chains` reports can be looked up directly.
          KnownDef kd{maybe_pair->first, insn, maybe_pair->second};
          known_defs.emplace(insn, kd);
        }
      }
    }
  }
  return known_defs;
}

void WrappedPrimitives::optimize_method(
    const TypeSystem& type_system,
    const cp::intraprocedural::FixpointIterator& intra_cp,
    const cp::WholeProgramState& /*wps*/,
    DexMethod* method,
    cfg::ControlFlowGraph& cfg) {
  if (!method::is_optimizable(method)) {
    return;
  }
  if (!contains_relevant_invoke(m_all_wrapped_apis, method)) {
    return;
  }

  TRACE(WP, 2, "optimize_method: %s", SHOW(method));
  TRACE(WP, 8, "Initial %s", SHOW(cfg));
  // Initial replay of the analysis, to find the instructions that write a
  // known wrapper to a register, and the constant each wrapper holds.
  auto known_defs = build_known_definitions(intra_cp, cfg);
  // The instructions that write each register a use reads, for the fallback
  // below. Not move-aware: a move-object is a definition of its own, which
  // `known_defs` does not hold, so the fallback leaves a call wrapped when a
  // copied wrapper may reach it.
  Lazy<live_range::UseDefChains> use_def_chains(
      [&]() { return live_range::Chains(cfg).get_use_def_chains(); });
  cfg::CFGMutation mutation(cfg);
  // Subsequent replay of analysis, which will set up mutations as needed.
  for (const auto& block : cfg.blocks()) {
    auto env = intra_cp.get_entry_state_at(block);
    // This block is unreachable
    if (env.is_bottom()) {
      continue;
    }
    auto last_insn = block->get_last_insn();
    auto ii = InstructionIterable(block);
    for (auto it = ii.begin(); it != ii.end(); it++) {
      auto cfg_it = block->to_cfg_instruction_iterator(it);
      auto move_result_it = cfg.move_result_of(cfg_it);

      auto* insn = cfg_it->insn;
      if (insn->has_method() &&
          m_all_wrapped_apis.count(insn->get_method()) > 0) {
        TRACE(WP, 2, "Relevant invoke: %s in B%zu", SHOW(insn), block->id());
        auto* ref = insn->get_method();
        const auto& twin = m_primitive_twins.at(ref);
        const auto& reg_env = env.get_register_environment();
        src_index_t first_arg = insn->opcode() == OPCODE_INVOKE_STATIC ? 0 : 1;

        // Finds where the literal of an argument the twin takes unboxed comes
        // from, if it is known.
        auto find_unboxing = [&](const PrimitiveTwin::UnboxedArg& arg)
            -> std::optional<Unboxing> {
          src_index_t idx = first_arg + arg.arg_index;
          auto current_reg = insn->src(idx);
          TRACE(WP, 2, "  Checking v%u", current_reg);
          Unboxing unboxing{
              idx, type::is_wide_type(arg.primitive), std::nullopt, {}};
          const auto& value = reg_env.get(current_reg);
          auto maybe_pair = extract_object_with_attr_value(value);
          if (maybe_pair != std::nullopt) {
            if (maybe_pair->first != arg.wrapper) {
              return std::nullopt;
            }
            TRACE(WP,
                  2,
                  " ** Instruction %s uses a known object with constant "
                  "value %" PRId64,
                  SHOW(insn),
                  maybe_pair->second);
            unboxing.literal = maybe_pair->second;
            return unboxing;
          }
          // Fall back to check if N known ObjectWithImmutAttr instances are
          // flowing into this call.
          TRACE(WP, 2,
                "  v%u is not a known object (i = %u); will fall back and "
                "look for multiple incoming definitions",
                current_reg, idx);
          live_range::Use use{insn, idx};
          auto f = use_def_chains->find(use);
          // Only check if there are multiple defs; a single def that was not
          // understood in the environment will have no value taking this
          // fallback path.
          if (f == use_def_chains->end() || f->second.size() <= 1) {
            return std::nullopt;
          }
          auto valid_defs = validate_known_defs(known_defs, f->second);
          // All types in valid_defs are the same, per validation step.
          if (valid_defs.empty() ||
              valid_defs.at(0).wrapper_type != arg.wrapper) {
            return std::nullopt;
          }
          TRACE(WP, 2, " ** Should be able to patch dataflow to this invoke!!");
          unboxing.defs = std::move(valid_defs);
          return unboxing;
        };

        // Inline the wrapped constant value and change method ref, if all
        // information is known.
        std::vector<Unboxing> unboxings;
        for (const auto& arg : twin.unboxed_args) {
          auto unboxing = find_unboxing(arg);
          if (unboxing == std::nullopt) {
            break;
          }
          unboxings.push_back(std::move(*unboxing));
        }
        if (unboxings.size() == twin.unboxed_args.size()) {
          auto make_const = [&](int64_t literal, reg_t literal_reg,
                                bool is_wide) {
            increment_consts();
            return (new IRInstruction(is_wide ? OPCODE_CONST_WIDE
                                              : OPCODE_CONST))
                ->set_literal(literal)
                ->set_dest(literal_reg);
          };
          auto* updated_insn = new IRInstruction(*insn);
          for (const auto& unboxing : unboxings) {
            auto literal_reg = unboxing.is_wide ? cfg.allocate_wide_temp()
                                                : cfg.allocate_temp();
            if (unboxing.literal != std::nullopt) {
              mutation.insert_before(cfg_it,
                                     {make_const(*unboxing.literal, literal_reg,
                                                 unboxing.is_wide)});
            } else {
              // All definitions of this argument share `literal_reg`, and each
              // of them writes the argument's register. The literal goes right
              // after the wrapper load succeeds, so the literal written last
              // matches the wrapper in the argument's register, and a load
              // that throws changes neither register.
              for (const auto& kd : unboxing.defs) {
                mutation.insert_after(
                    cfg.find_insn(kd.move_result),
                    {make_const(kd.primitive_value, literal_reg,
                                unboxing.is_wide)});
              }
            }
            updated_insn->set_src(unboxing.src_index, literal_reg);
          }
          updated_insn->set_method(twin.method);
          if (needs_cast(type_system, ref, twin.method)) {
            auto* to_type = twin.method->get_class();
            auto opcode = is_interface(type_class(to_type))
                              ? OPCODE_INVOKE_INTERFACE
                              : OPCODE_INVOKE_VIRTUAL;
            auto obj_reg = cfg.allocate_temp();
            auto* cast = (new IRInstruction(OPCODE_CHECK_CAST))
                             ->set_type(to_type)
                             ->set_src(0, insn->src(0));
            auto* move_pseudo =
                (new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))
                    ->set_dest(obj_reg);
            updated_insn->set_opcode(opcode);
            updated_insn->set_src(0, obj_reg);
            mutation.insert_before(cfg_it, {cast, move_pseudo});
            increment_casts();
          }
          std::vector<IRInstruction*> replacements{updated_insn};
          if (!move_result_it.is_end()) {
            replacements.push_back(new IRInstruction(*move_result_it->insn));
          }
          mutation.replace(cfg_it, replacements);
        }
      }
      intra_cp.analyze_instruction(insn, &env, insn == last_insn->insn);
    }
  }
  mutation.flush();
  TRACE(WP, 8, "Post edit %s %s", SHOW(method), SHOW(cfg));
}

bool is_wrapped_api(const DexMethodRef* ref) {
  auto* wp_instance = get_instance();
  if (wp_instance == nullptr) {
    return false;
  }
  return wp_instance->is_wrapped_api(ref);
}

void optimize_method(const TypeSystem& type_system,
                     const cp::intraprocedural::FixpointIterator& intra_cp,
                     const cp::WholeProgramState& wps,
                     DexMethod* method,
                     cfg::ControlFlowGraph& cfg) {
  auto* wp_instance = get_instance();
  if (wp_instance == nullptr) {
    return;
  }
  wp_instance->optimize_method(type_system, intra_cp, wps, method, cfg);
}
} // namespace wrapped_primitives
