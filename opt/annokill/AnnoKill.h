/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

#include <string>
#include <vector>

#include "ConcurrentContainers.h"
#include "DeterministicContainers.h"

class DexAnnotation;
class DexAnnotationSet;

class AnnoKill {
 public:
  using AnnoSet = UnorderedSet<const DexType*>;
  using AnnoNames = std::vector<std::string>;

  struct AnnoKillStats {
    size_t annotations{0};
    size_t annotations_killed{0};
    size_t class_asets{0};
    size_t class_asets_cleared{0};
    size_t method_asets{0};
    size_t method_asets_cleared{0};
    size_t method_param_asets{0};
    size_t method_param_asets_cleared{0};
    size_t field_asets{0};
    size_t field_asets_cleared{0};
    size_t visibility_build_count{0};
    size_t visibility_runtime_count{0};
    size_t visibility_system_count{0};
    size_t signatures_killed{0};

    AnnoKillStats() = default;

    AnnoKillStats& operator+=(const AnnoKillStats& rhs) {
      annotations += rhs.annotations;
      annotations_killed += rhs.annotations_killed;
      class_asets += rhs.class_asets;
      class_asets_cleared += rhs.class_asets_cleared;
      method_asets += rhs.method_asets;
      method_asets_cleared += rhs.method_asets_cleared;
      method_param_asets += rhs.method_param_asets;
      method_param_asets_cleared += rhs.method_param_asets_cleared;
      field_asets += rhs.field_asets;
      field_asets_cleared += rhs.field_asets_cleared;
      visibility_build_count += rhs.visibility_build_count;
      visibility_runtime_count += rhs.visibility_runtime_count;
      visibility_system_count += rhs.visibility_system_count;
      signatures_killed += rhs.signatures_killed;
      return *this;
    }
  };

  AnnoKill(Scope& scope,
           bool only_force_kill,
           bool kill_bad_signatures,
           const AnnoNames& keep,
           const AnnoNames& kill,
           const AnnoNames& force_kill,
           const UnorderedMap<std::string, std::vector<std::string>>&
               class_hierarchy_keep_annos,
           const UnorderedMap<std::string, std::vector<std::string>>&
               annotated_keep_annos);

  bool kill_annotations();
  UnorderedSet<const DexType*> build_anno_keep(DexAnnotationSet* aset) const;
  bool should_kill_bad_signature(DexAnnotation* da) const;
  AnnoKillStats get_stats() const { return m_stats; }

 private:
  // Gets the set of all annotations referenced in code
  // either by the use of SomeClass.class, as a parameter of a method
  // call or if the annotation is a field of a class.
  AnnoSet get_referenced_annos();

  // Retrieves the list of annotation instances that match the given set
  // of annotation types to be removed.
  AnnoSet get_removable_annotation_instances();

  void cleanup_aset(DexAnnotationSet* aset,
                    const AnnoSet& referenced_annos,
                    AnnoKillStats& stats,
                    const UnorderedSet<const DexType*>& keep_annos =
                        UnorderedSet<const DexType*>{}) const;
  void count_annotation(const DexAnnotation* da, AnnoKillStats& stats) const;

  Scope& m_scope;
  UnorderedSet<DexClass*> m_scope_set;
  const bool m_only_force_kill;
  const bool m_kill_bad_signatures;
  AnnoSet m_kill;
  AnnoSet m_force_kill;
  AnnoSet m_keep;
  AnnoKillStats m_stats;

  mutable AtomicMap<std::string_view, size_t> m_build_anno_map;
  mutable AtomicMap<std::string_view, size_t> m_runtime_anno_map;
  mutable AtomicMap<std::string_view, size_t> m_system_anno_map;
  UnorderedMap<const DexType*, UnorderedSet<const DexType*>>
      m_anno_class_hierarchy_keep;
  UnorderedMap<const DexType*, UnorderedSet<const DexType*>>
      m_annotated_keep_annos;
};

class AnnoKillPass : public Pass {
 public:
  AnnoKillPass() : Pass("AnnoKillPass") {}

  std::string get_config_doc() override {
    return "Removes build- and runtime-visible annotations from classes, "
           "methods, parameters and fields, except annotation types "
           "referenced from code and those protected by `keep_annos` or the "
           "keep maps, and deletes annotation classes that are not "
           "referenced or listed in `keep_annos`. ProGuard keep rules do not "
           "protect annotations in this pass, so list annotations your app "
           "reads only through reflection in `keep_annos`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
        {UltralightCodePatterns, Preserves},
    };
  }

  explicit AnnoKillPass(const std::string& name) : Pass(name) {}

  void bind_config() override {
    bind("keep_annos", {}, m_keep_annos,
         "Annotation types the pass never removes: their instances stay "
         "everywhere and their classes are not deleted, taking precedence "
         "over `kill_annos` and `force_kill_annos`. List annotations that "
         "are read reflectively without being named in app code, such as "
         "`Landroid/webkit/JavascriptInterface;`, which the platform looks "
         "up on app methods.");
    bind("kill_annos", {}, m_kill_annos);
    bind("force_kill_annos", {}, m_force_kill_annos,
         "Removes the listed annotation types even when they are system "
         "annotations such as `Ldalvik/annotation/InnerClass;` or "
         "`Ldalvik/annotation/Signature;`, which saves space but breaks "
         "reflection that relies on them, such as generic type lookups. "
         "Code references, `keep_annos` and the keep maps still take "
         "precedence, and with `only_force_kill` these are the only "
         "annotation classes the pass deletes.");
    bind("kill_bad_signatures", false, m_kill_bad_signatures,
         "Removes generic `Signature` annotations that name a class which "
         "cannot be resolved or which earlier passes removed from the app. "
         "The keep options and `force_kill_annos` decide first.");
    bind("class_hierarchy_keep_annos", {}, m_class_hierarchy_keep_annos,
         "Keeps the listed annotations on a class or interface and on "
         "every class that extends or implements it, directly or "
         "indirectly. Annotations on their fields and methods are not "
         "protected.");
    bind("annotated_keep_annos", {}, m_annotated_keep_annos,
         "When a class, method, parameter or field carries the key "
         "annotation, the listed annotations on that same declaration are "
         "kept, for example generic `Signature` metadata on fields of a "
         "JSON model. The key annotation itself is not protected by this "
         "map.");
    bind("only_force_kill", false, m_only_force_kill,
         "Restricts the pass to removing only the annotation types listed "
         "in `force_kill_annos` and `kill_annos` (plus broken `Signature`s "
         "with `kill_bad_signatures`) and to deleting only the "
         "`force_kill_annos` classes, leaving all other annotations in "
         "place. Use it for an extra instance of the pass that strips "
         "selected system annotations without the default sweep.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  std::unique_ptr<Pass> clone(const std::string& new_name) const override {
    return std::make_unique<AnnoKillPass>(new_name);
  }

 private:
  std::vector<std::string> m_keep_annos;
  std::vector<std::string> m_kill_annos;
  std::vector<std::string> m_force_kill_annos;
  UnorderedMap<std::string, std::vector<std::string>>
      m_class_hierarchy_keep_annos;
  UnorderedMap<std::string, std::vector<std::string>> m_annotated_keep_annos;
  bool m_kill_bad_signatures;

 protected:
  bool m_only_force_kill;
};
