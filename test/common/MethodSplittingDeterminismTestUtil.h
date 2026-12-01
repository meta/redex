/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <algorithm>
#include <array>
#include <atomic>
#include <iterator>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "ControlFlow.h"
#include "Creators.h"
#include "Debug.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "Show.h"
#include "TypeUtil.h"

// The class the region determinism tests split, shared by the unit test (which
// drives `split_methods_in_stores`) and the integration test (which runs the
// pass through a PassManager).
namespace method_splitting_determinism_test {

// DO NOT alphabetize. The names are deliberately out of alphabetical order, so
// the order in which the splitter meets the methods is not their name order.
inline constexpr std::array<const char*, 4> kInterleavedMethodNames = {
    "zMethodA", "mMethodB", "aMethodC", "qMethodD"};

// The size of each of a method's two cold arms, in `sput`s. The sizes span the
// size at which the net cost model starts to admit a split, so some methods
// split and some do not.
inline constexpr std::array<size_t, 4> kColdArmSizes = {2, 20, 30, 35};

// A method of `class_name` with two equal cold arms, each a region that
// returns to hot code:
//
//   if (x != 0) { <method>_a_0 = x; ... }   // cold
//   x = x + x;
//   if (x == 0) { <method>_b_0 = x; ... }   // cold, the same size
//   x = x + x; <method>_tail_0 = x; ...
//
// The two regions have the same net saving, so only the emission tie-break
// orders them, and so names them `$region0` and `$region1`. The fields say
// which arm a split took. The hot tail is large enough that no hot-cold suffix
// from an arm pays more than its region.
inline std::string make_method_code(std::string_view class_name,
                                    std::string_view method_name,
                                    size_t arm_size) {
  const auto src_block = [&](int id, std::string_view weights) {
    std::ostringstream oss;
    oss << "  (.src_block \"" << class_name << "." << method_name << ":(I)V\" "
        << id << " " << weights << ")\n";
    return oss.str();
  };
  const auto stores = [&](std::string_view arm, size_t n) {
    std::ostringstream oss;
    for (size_t i = 0; i < n; ++i) {
      oss << "  (sput v0 \"LFoo;." << method_name << "_" << arm << "_" << i
          << ":I\")\n";
    }
    return oss.str();
  };
  std::ostringstream code;
  code << "(\n  (load-param v0)\n"
       << src_block(0, "(1.0 1.0)") << "  (if-eqz v0 :join)\n"
       << src_block(1, "(0.0 0.0)") << stores("a", arm_size) << "  (:join)\n"
       << src_block(2, "(1.0 1.0)") << "  (add-int v0 v0 v0)\n"
       << "  (if-nez v0 :rejoin)\n"
       << src_block(3, "(0.0 0.0)") << stores("b", arm_size) << "  (:rejoin)\n"
       << src_block(4, "(1.0 1.0)") << "  (add-int v0 v0 v0)\n"
       << stores("tail", 20) << "  (return-void)\n)\n";
  return code.str();
}

// Numbers the classes `build_multi_method_class` makes.
inline std::atomic<size_t> class_counter{0};

// A new class `<class_prefix><n>;` holding one method per interleaved name.
inline DexClass* build_multi_method_class(std::string_view class_prefix) {
  const std::string class_name = std::string(class_prefix) +
                                 std::to_string(class_counter.fetch_add(1)) +
                                 ";";
  ClassCreator cc{DexType::make_type(class_name)};
  cc.set_super(type::java_lang_Object());
  for (size_t i = 0; i < kInterleavedMethodNames.size(); ++i) {
    const char* method_name = kInterleavedMethodNames[i];
    auto code = assembler::ircode_from_string(
        make_method_code(class_name, method_name, kColdArmSizes[i]));
    always_assert(code != nullptr);
    auto* m = DexMethod::make_method(class_name + "." + method_name + ":(I)V")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC, std::move(code),
                                  /* is_virtual */ false);
    m->set_deobfuscated_name(show(m));
    m->get_code()->build_cfg();
    cc.add_method(m);
  }
  return cc.create();
}

// A split's name and the sorted names of the fields its instructions
// reference. The name alone (`base$split$<kind>$region...<index>`) says nothing
// about WHERE the splitter cut; the fields do. Reads the CFG when one is
// built, the linear code otherwise.
inline std::string split_signature(DexMethod* m) {
  std::vector<std::string> fields;
  const auto collect = [&fields](const IRInstruction* insn) {
    if (insn->has_field()) {
      fields.push_back(insn->get_field()->get_name()->str_copy());
    }
  };
  auto* code = m->get_code();
  if (code != nullptr && code->cfg_built()) {
    for (auto& mie : cfg::InstructionIterable(code->cfg())) {
      collect(mie.insn);
    }
  } else if (code != nullptr) {
    for (auto& mie : ir_list::InstructionIterable(*code)) {
      collect(mie.insn);
    }
  }
  std::sort(fields.begin(), fields.end());
  std::ostringstream oss;
  oss << m->str() << " {";
  for (const auto& f : fields) {
    oss << f << ",";
  }
  oss << "}";
  return oss.str();
}

// The splits of one run, as sorted signatures.
inline std::vector<std::string> split_signatures(
    const std::vector<DexMethod*>& splits) {
  std::vector<std::string> out;
  out.reserve(splits.size());
  for (auto* m : splits) {
    out.push_back(split_signature(m));
  }
  std::sort(out.begin(), out.end());
  return out;
}

// Whether every host that split did so in both arms, naming the split of its
// later arm `b` `$region0` and of its earlier arm `a` `$region1`: one emission
// counter per host, and equal ranks emitted by descending block id.
inline bool arms_named_by_descending_id(const std::vector<DexMethod*>& splits,
                                        std::string* why) {
  std::vector<std::string> sigs = split_signatures(splits);
  for (const char* method_name : kInterleavedMethodNames) {
    const std::string base = std::string(method_name) + "$split$";
    std::vector<std::string> mine;
    std::copy_if(sigs.begin(), sigs.end(), std::back_inserter(mine),
                 [&](const std::string& s) { return s.starts_with(base); });
    if (mine.empty()) {
      continue;
    }
    const auto arm_of = [&](const std::string& s) {
      if (s.find(std::string(method_name) + "_a_") != std::string::npos) {
        return 'a';
      }
      return s.find(std::string(method_name) + "_b_") != std::string::npos
                 ? 'b'
                 : '?';
    };
    // The number that ends the split's name: its index in its host's counter.
    const auto index_of = [](const std::string& s) {
      const auto name = s.substr(0, s.find(' '));
      return name.substr(name.find_last_not_of("0123456789") + 1);
    };
    if (mine.size() != 2 || index_of(mine[0]) != "0" ||
        index_of(mine[1]) != "1" || arm_of(mine[0]) != 'b' ||
        arm_of(mine[1]) != 'a') {
      std::ostringstream oss;
      for (const auto& s : mine) {
        oss << s << "\n";
      }
      *why = oss.str();
      return false;
    }
  }
  return true;
}

} // namespace method_splitting_determinism_test
