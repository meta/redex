/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "Pass.h"

/*
 * This pass removes or replaces the accesses of fields whose values nothing
 * can observe. Each accessed field that `can_remove` accepts and is not in
 * `blocklist_types` or `blocklist_classes` falls into the first of these
 * enabled categories that it matches:
 *
 * - Unread fields (`remove_unread_fields`): a field that is never read can
 *   still keep the object it references alive. A write to it is removed
 *   only if the field's type has no lifetime anyone may rely on (primitives,
 *   String, Class, boxed primitives, enums; `TypeLifetimes`), the type is in
 *   `allowlist_types`, which waives the lifetime check, or, with
 *   `remove_vestigial_objects_written_fields`, every potentially non-zero
 *   value written to the field is a fresh allocation that `FieldWrites`
 *   finds stored only into unread fields, with no other escape or capture
 *   that matters for its lifetime.
 *   Other writes stay and are counted as `unremovable_unread_field_puts`.
 * - Unwritten fields (`remove_unwritten_fields`): a field that is never
 *   written and has no non-zero static value gets the result of each read
 *   replaced by zero.
 * - Zero-written fields (`remove_zero_written_fields`): a field whose every
 *   write stores a literal zero (`FieldWrites`) and that has no non-zero
 *   static value loses its writes and gets the result of each read replaced
 *   by zero.
 *
 * The pass rewrites field instructions, not method handles of the fields; a
 * rewritten static access can leave an `init-class`. It then shrinks each
 * method it changed. The code of methods marked `no_optimizations` is left
 * alone; the pass counts the field accesses in it but learns no stored value
 * from it (see `field_op_tracker::FieldWrites`).
 *
 * This pass relies on RemoveUnreachablePass running afterward to remove the
 * definitions of those fields entirely.
 *
 * Possible future work: This could be extended to eliminate fields that are
 * only used in non-escaping contexts.
 */
namespace remove_unused_fields {

constexpr const char* REMOVED_FIELDS_FILENAME = "redex-removed-fields.txt";

struct Config {
  bool remove_unread_fields;
  bool remove_unwritten_fields;
  bool remove_zero_written_fields;
  bool remove_vestigial_objects_written_fields;
  UnorderedSet<const DexType*> blocklist_types;
  UnorderedSet<const DexType*> blocklist_classes;
  UnorderedSet<const DexType*> allowlist_types;
};

// The fields of `scope` with a write that the pass, configured by `config`,
// removes because nothing reads the field. The code of every method must have
// its CFG built. A field is listed when the pass removes at least one of its
// writes; it may also have writes the pass keeps, such as those in methods
// marked `no_optimizations`.
UnorderedSet<const DexField*> fields_with_removable_unread_writes(
    const Config& config, const Scope& scope);

class PassImpl : public Pass {
 public:
  PassImpl() : Pass("RemoveUnusedFieldsPass") {}

  std::string get_config_doc() override {
    return "Drops eligible writes to unread fields and folds reads to zero "
           "or null when the field can only hold that value. It leaves the "
           "field definitions in place, so run `RemoveUnreachablePass` "
           "afterward to delete those no longer referenced. Run this pass "
           "after `IntrinsifyNullChecksPass` and before "
           "`InitClassLoweringPass`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {SpuriousGetClassCallsInterned, RequiresAndPreserves},
    };
  }

  void bind_config() override {
    bind("remove_unread_fields", true, m_config.remove_unread_fields,
         "Drops writes to unread fields whose type is primitive or one "
         "Redex treats as having no observable object lifetime, such as "
         "strings and boxed values. `allowlist_types` bypasses the "
         "lifetime check, and `remove_vestigial_objects_written_fields` "
         "can extend removal to other reference fields.");
    bind("remove_unwritten_fields", true, m_config.remove_unwritten_fields,
         "Folds reads of eligible fields with no writes and no nonzero "
         "initial value to zero, `false`, or null.");
    bind("remove_zero_written_fields",
         true,
         m_config.remove_zero_written_fields,
         "Folds reads of eligible fields that only hold zero or null and "
         "removes their zero or null writes. If `remove_unread_fields` "
         "handles the field first, its own write-removal rules apply "
         "instead.");
    bind("remove_vestigial_objects_written_fields", true,
         m_config.remove_vestigial_objects_written_fields,
         "Lets `remove_unread_fields` drop writes to more reference "
         "fields. The field qualifies if each non-null value written to it "
         "is a fresh object or array that is stored only into unread "
         "fields, with no other escape or capture that matters for its "
         "lifetime, and that retains no other object with an observable "
         "lifetime.");
    bind("blocklist_types",
         {},
         m_config.blocklist_types,
         "Fields with these types will never be removed.",
         Configurable::bindflags::types::warn_if_unresolvable);
    bind("blocklist_classes",
         {},
         m_config.blocklist_classes,
         "Fields in these classes will never be removed.");
    bind("allowlist_types",
         {},
         m_config.allowlist_types,
         "Fields with these types that are otherwise eligible to be removed "
         "will be removed regardless of their lifetime dependencies.");

    // These options make it a bit more convenient to bisect the list of removed
    // fields to isolate one that's causing issues.
    bind("export_removed",
         false,
         m_export_removed,
         "Write all removed fields to " + std::string(REMOVED_FIELDS_FILENAME));
  }

  void run_pass(DexStoresVector& stores,
                ConfigFiles& conf,
                PassManager& mgr) override;

  const Config& get_config() const { return m_config; }

 private:
  Config m_config;
  bool m_export_removed;
};

} // namespace remove_unused_fields
