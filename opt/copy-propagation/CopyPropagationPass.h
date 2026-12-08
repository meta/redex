/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "CopyPropagation.h"
#include "Pass.h"

class CopyPropagationPass : public Pass {
 public:
  CopyPropagationPass() : Pass("CopyPropagationPass") {}

  // Never shares the result of a const-method-handle or const-method-type
  // between loads (get_src_value gives neither a reusable value), and takes
  // the operand widths of invoke-polymorphic and invoke-custom from their
  // call-site prototypes, before and after register allocation; after it, it
  // leaves the registers of their range forms in place, as for every opcode
  // with a range form. It needs nothing else for dex 037 or 038: it rewrites
  // one method at a time, so an interface's default and static methods are code
  // like any other; invoke-super and invoke-static to an interface method take
  // their operand widths from the method reference like other method invokes;
  // and it never reads the encoded values of static fields or annotations,
  // where dex 038 allows method handles and method types.
  int pass_support_dex_version() override {
    return dex_version::kConstMethodHandles;
  }

  std::string get_config_doc() override {
    return "Within each method, tracks which registers are known to hold the "
           "same value and deletes writes that store a value the destination "
           "already holds: moves between registers that are already copies "
           "of each other and, depending on the options, repeated loads of "
           "the same constant, string, class or static final field. It can "
           "also rewrite instruction operands to use one representative "
           "register per group of copies, which a later `LocalDcePass` can "
           "turn into fewer moves. It may run before or after register "
           "allocation; after allocation it only picks registers the "
           "instruction encoding can address.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoInitClassInstructions, Preserves},
        {NoUnreachableInstructions, Preserves},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
        {RenameClass, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  void bind_config() override {
    // This option can only be safely enabled in verify-none. `run_pass` will
    // override this value to false if we aren't in verify-none. Here's why:
    //
    // const v0, 0
    // sput v0, someFloat   # uses v0 as a float
    // const v0, 0          # This could be eliminated (in verify-none)
    // sput v0, someInt     # uses v0 as an int
    //
    // The android verifier insists on having the second const load because
    // using v0 as a float gives it type float. But, in reality the bits in the
    // register are the same, so in verify none mode, we can eliminate the
    // second const load
    //
    // TODO: detect the type of constant for each alias group
    bind("eliminate_const_literals", false, m_config.eliminate_const_literals,
         "Lets the pass remove duplicate numeric loads even when identical "
         "bits are used as different types. Redex ignores this setting "
         "outside verify-none mode because Android verification can reject "
         "the rewritten code. Wide literals also require `wide_registers`.");
    bind("eliminate_const_literals_with_same_type_demands", true,
         m_config.eliminate_const_literals_with_same_type_demands,
         "Lets the pass remove duplicate numeric loads when the literal "
         "and the type required by its uses match. Wide literals also "
         "require `wide_registers`. This option is ignored while "
         "`eliminate_const_literals` is active.");
    bind("eliminate_const_strings", true, m_config.eliminate_const_strings,
         "Lets the pass reuse a register that already holds the same "
         "string and remove redundant `const-string` loads.");
    bind("eliminate_const_classes", true, m_config.eliminate_const_classes,
         "Lets the pass reuse a register that already holds the same class "
         "object and remove redundant `const-class` loads.");
    bind("replace_with_representative", true,
         m_config.replace_with_representative,
         "Lets instructions read one register instead of several copies of "
         "the same value, so later dead-code elimination can remove more "
         "moves. After register allocation, Redex only substitutes "
         "registers the instruction can encode and leaves range "
         "instructions alone.");
    bind("wide_registers", true, m_config.wide_registers,
         "Lets the pass remove redundant copies of 64-bit values held in "
         "register pairs. It also enables tracking of wide literal loads "
         "and wide static-final reads when their corresponding options are "
         "on.");
    bind("static_finals", true, m_config.static_finals,
         "Lets the pass reuse reads of the same `static final` field or "
         "remove a redundant read.");
    bind("debug", false, m_config.debug,
         "Debugging aid: processes methods on a single thread and, after "
         "transforming each method, checks it with the IR type checker, "
         "aborting the run if the result is inconsistent (with the "
         "method's code before and after printed when tracing is enabled). "
         "Slows the pass down; it does not change its output.");
  }

  copy_propagation_impl::Config m_config;
};
