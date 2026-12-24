/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "DexOutput.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "DexAnnotation.h"
#include "DexCallSite.h"
#include "DexDefs.h"
#include "DexIdx.h"
#include "DexInstruction.h"
#include "DexLoader.h"
#include "DexPosition.h"
#include "IODIMetadata.h"
#include "IODIPlan.h"
#include "IRAssembler.h"
#include "InstructionLowering.h"
#include "MethodProfiles.h"
#include "ProguardMap.h"
#include "RedexOptions.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "Show.h"
#include "TypeUtil.h"
#include "Walkers.h"
#include <algorithm>
#include <cstring>
#include <fstream>
#include <gtest/gtest.h>
#include <iterator>
#include <json/reader.h>
#include <json/value.h>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <sstream>

class IODIMetadataTest : public RedexTest {};

TEST_F(IODIMetadataTest, SerializationUsesMethodIdentityNotInsertionOrder) {
  ClassCreator creator(DexType::make_type("LOrderedIodi;"));
  creator.set_super(type::java_lang_Object());
  std::vector<DexMethod*> methods;
  for (size_t i = 0; i < 16; ++i) {
    auto name = std::string("m") + (i < 10 ? "0" : "") + std::to_string(i);
    auto* method = DexMethod::make_method("LOrderedIodi;." + name + ":()V")
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
    creator.add_method(method);
    methods.push_back(method);
  }
  creator.create();
  ClassCreator second(DexType::make_type("LSecondOrderedIodi;"));
  second.set_super(type::java_lang_Object());
  auto* other = DexMethod::make_method("LSecondOrderedIodi;.a:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  second.add_method(other);
  second.create();
  std::vector<std::pair<std::string, uint64_t>> expected;
  for (size_t i = 0; i < methods.size(); ++i) {
    auto name =
        std::string("OrderedIodi.m") + (i < 10 ? "0" : "") + std::to_string(i);
    if (i % 3 != 0) {
      name += "@" + std::to_string(i % 3);
    }
    expected.emplace_back(name, i + 1);
  }
  methods.push_back(other);
  expected.emplace_back("SecondOrderedIodi.a@1", methods.size());
  std::string first;
  for (bool reverse : {false, true}) {
    IODIMetadata metadata;
    UnorderedMap<DexMethod*, uint64_t> ids;
    for (size_t i = 0; i < methods.size(); ++i) {
      const size_t index = reverse ? methods.size() - i - 1 : i;
      metadata.set_iodi_layer(methods[index], index % 3);
      ids.emplace(methods[index], index + 1);
    }
    std::ostringstream stream;
    metadata.write(stream, ids);
    const auto bytes = stream.str();
    if (!reverse) {
      first = bytes;
    } else {
      EXPECT_EQ(first, bytes);
    }
    ASSERT_GE(bytes.size(), 16u);
    uint32_t count;
    std::memcpy(&count, bytes.data() + 8, sizeof(count));
    ASSERT_EQ(count, expected.size());
    size_t offset = 16;
    std::vector<std::pair<std::string, uint64_t>> actual;
    for (uint32_t i = 0; i < count; ++i) {
      ASSERT_GE(bytes.size() - offset, 10u);
      uint16_t length;
      uint64_t id;
      std::memcpy(&length, bytes.data() + offset, sizeof(length));
      std::memcpy(&id, bytes.data() + offset + 2, sizeof(id));
      offset += 10;
      ASSERT_GE(bytes.size() - offset, length);
      actual.emplace_back(bytes.substr(offset, length), id);
      offset += length;
    }
    EXPECT_EQ(actual, expected);
    EXPECT_EQ(offset, bytes.size());
  }
}

class MethodSymbolOrderTest : public RedexTest {};

TEST_F(MethodSymbolOrderTest, EmitsRecordsInDexMethodIndexOrder) {
  ClassCreator creator(DexType::make_type("LOrderedSymbols;"));
  creator.set_super(type::java_lang_Object());
  std::vector<uint32_t> expected_indices;
  std::vector<std::string> expected_names;
  for (uint32_t i = 0; i < 16; ++i) {
    expected_indices.push_back(i);
    expected_names.push_back(std::string("m") + (i < 10 ? "0" : "") +
                             std::to_string(i));
    const size_t index = (i * 7) % 16;
    const auto name =
        std::string("m") + (index < 10 ? "0" : "") + std::to_string(index);
    auto* method =
        DexMethod::make_method(std::string("LOrderedSymbols;.") + name + ":()V")
            ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
    method->set_code(assembler::ircode_from_string("((return-void))"));
    creator.add_method(method);
  }
  DexStore store("classes");
  store.add_classes({creator.create()});
  DexStoresVector stores;
  stores.push_back(std::move(store));
  instruction_lowering::normalize_cfg(stores);
  instruction_lowering::run(stores);
  auto& classes = stores[0].get_dexen()[0];
  auto temp = redex::make_tmp_dir("symbol-order-%%%%-%%%%");
  redex::create_directories(temp.path + "/meta");
  ConfigFiles config(Json::Value(Json::objectValue), temp.path);
  const auto dex_path = temp.path + "/classes.dex";
  std::unique_ptr<PositionMapper> mapper(
      PositionMapper::make(temp.path + "/positions"));
  DexOutput output(dex_path.c_str(), &classes,
                   std::make_shared<GatheredTypes>(&classes), true, 0,
                   &stores[0].get_name(), 0, DebugInfoKind::PerMethodDebug,
                   nullptr, config, mapper.get(), nullptr, nullptr);
  output.prepare(SortMode::DEFAULT, {SortMode::DEFAULT}, config, "dex\n035");
  output.write();
  std::ifstream input(config.metafile("redex-method-id-map.txt"));
  uint32_t method_index;
  uint32_t signature_word;
  std::string name;
  std::string class_name;
  std::vector<uint32_t> indices;
  std::vector<std::string> names;
  while (input >> method_index >> signature_word >> name >> class_name) {
    indices.push_back(method_index);
    names.push_back(name);
  }
  EXPECT_EQ(indices, expected_indices);
  EXPECT_EQ(names, expected_names);
}

class InvokeMapTest : public RedexTest {
 protected:
  // Lowers and writes every dex of `stores[0]`, in order, and returns the bytes
  // of the invoke map they append to.
  static std::string write_invoke_map(DexStoresVector& stores) {
    instruction_lowering::normalize_cfg(stores);
    instruction_lowering::run(stores);
    auto temp = redex::make_tmp_dir("invoke-map-%%%%-%%%%");
    redex::create_directories(temp.path + "/meta");
    ConfigFiles config(Json::Value(Json::objectValue), temp.path);
    std::unique_ptr<PositionMapper> mapper(
        PositionMapper::make(temp.path + "/positions"));
    auto& dexen = stores[0].get_dexen();
    for (size_t dex = 0; dex < dexen.size(); ++dex) {
      auto& classes = dexen[dex];
      const auto dex_path =
          temp.path + "/classes" + std::to_string(dex) + ".dex";
      DexOutput output(
          dex_path.c_str(), &classes, std::make_shared<GatheredTypes>(&classes),
          true, 0, &stores[0].get_name(), dex, DebugInfoKind::PerMethodDebug,
          nullptr, config, mapper.get(), nullptr, nullptr);
      output.prepare(SortMode::DEFAULT, {SortMode::DEFAULT}, config,
                     "dex\n035");
      output.write();
    }
    std::ifstream input(config.metafile("redex-invoke-map.jsonl"),
                        std::ios::binary);
    std::ostringstream bytes;
    bytes << input.rdbuf();
    return bytes.str();
  }
};

// A line names the caller and lists each of its virtual or interface calls in
// code order, with the call's offset in code units and its callee; the JSON
// writer orders an object's keys by name.
TEST_F(InvokeMapTest, WritesEveryCallOfACaller) {
  ClassCreator creator(DexType::make_type("LInvokeMapC;"));
  creator.set_super(type::java_lang_Object());
  for (const auto* callee : {"a", "b"}) {
    auto* method =
        DexMethod::make_method(std::string("LInvokeMapC;.") + callee + ":()V")
            ->make_concrete(ACC_PUBLIC, true);
    method->set_code(assembler::ircode_from_string(
        "((load-param-object v0) (return-void))"));
    creator.add_method(method);
  }
  auto* caller = DexMethod::make_method("LInvokeMapC;.c:()V")
                     ->make_concrete(ACC_PUBLIC, true);
  caller->set_code(assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (invoke-virtual (v0) "LInvokeMapC;.a:()V")
      (invoke-virtual (v0) "LInvokeMapC;.b:()V")
      (return-void)
    )
  )"));
  creator.add_method(caller);
  auto* cls = creator.create();
  DexStore store("classes");
  store.add_classes({cls});
  DexStoresVector stores;
  stores.push_back(std::move(store));

  // Each `invoke-virtual {v0}` takes three code units.
  const std::string expected =
      R"({"caller":"LInvokeMapC;.c:()V","invokes":[)"
      R"({"callee":"LInvokeMapC;.a:()V","kind":"virtual","offset":0},)"
      R"({"callee":"LInvokeMapC;.b:()V","kind":"virtual","offset":3}]})"
      "\n";
  EXPECT_EQ(write_invoke_map(stores), expected);
}

// The invoke map has one line per method with a virtual or interface call, in
// walk order, and each dex's lines are appended after the previous dex's. The
// walk visits direct methods before virtual ones, so the direct method `z`
// comes before the virtual methods `m*`, although its method index is higher.
TEST_F(InvokeMapTest, WritesOneLinePerCallerInWalkOrderAcrossDexes) {
  auto make_class = [](const std::string& name) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    auto* direct = DexMethod::make_method(name + ".z:(" + name + ")V")
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
    direct->set_code(assembler::ircode_from_string(
        "((load-param-object v0) (invoke-virtual (v0) \"" + name +
        ".m0:()V\") (return-void))"));
    creator.add_method(direct);
    for (int i = 0; i < 12; ++i) {
      auto* method =
          DexMethod::make_method(name + ".m" + std::to_string(i) + ":()V")
              ->make_concrete(ACC_PUBLIC, true);
      // Every third method has no call, so it gets no line.
      method->set_code(assembler::ircode_from_string(
          i % 3 == 1 ? "((load-param-object v0) (return-void))"
                     : "((load-param-object v0) "
                       "(invoke-virtual (v0) \"" +
                           name +
                           ".m0:()V\") "
                           "(return-void))"));
      creator.add_method(method);
    }
    return creator.create();
  };
  auto* class_a = make_class("LInvokeMapA;");
  auto* class_b = make_class("LInvokeMapB;");
  DexStore store("classes");
  store.add_classes({class_a});
  store.add_classes({class_b});
  DexStoresVector stores;
  stores.push_back(std::move(store));
  std::vector<std::string> expected_callers;
  for (auto& classes : stores[0].get_dexen()) {
    walk::methods(classes, [&](DexMethod* m) {
      const auto name = m->get_name()->str_copy();
      if (name == "z" || std::stoi(name.substr(1)) % 3 != 1) {
        expected_callers.push_back(show(m));
      }
    });
  }
  ASSERT_EQ(expected_callers.size(), 18u);
  ASSERT_EQ(expected_callers[0], "LInvokeMapA;.z:(LInvokeMapA;)V");

  std::vector<std::string> callers;
  std::istringstream lines(write_invoke_map(stores));
  std::string line;
  while (std::getline(lines, line)) {
    Json::Value entry;
    ASSERT_TRUE(Json::Reader().parse(line, entry)) << line;
    callers.push_back(entry["caller"].asString());
    EXPECT_EQ(entry["invokes"].size(), 1u) << line;
  }
  EXPECT_EQ(callers, expected_callers);
}

class FixJumbosTest : public RedexTest {};

// Writing a dex gives each `const-string` the width its string's index needs:
// `const-string/jumbo` exactly for indices of 0x10000 and above. The strings
// "s00000".."s69999" sort after every other string of the dex, so the one
// named k has index `num_strings - 70000 + k`. They are spread over several
// classes. Before writing, the loads of even-numbered strings get the jumbo
// width and the others the narrow one, so that on both sides of 0x10000 some
// loads start with the width they need and some with the other one.
TEST_F(FixJumbosTest, WritingPicksTheWidthEachStringIndexNeeds) {
  constexpr int kClasses = 7;
  constexpr int kMethodsPerClass = 10;
  constexpr int kStringsPerMethod = 1000;
  constexpr int kStrings = kClasses * kMethodsPerClass * kStringsPerMethod;
  auto string_name = [](int k) {
    const auto digits = std::to_string(k);
    return "s" + std::string(5 - digits.size(), '0') + digits;
  };
  DexStore store("classes");
  std::vector<DexClass*> classes_to_add;
  int next = 0;
  for (int c = 0; c < kClasses; ++c) {
    const auto name = "LJumbo" + std::to_string(c) + ";";
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    for (int m = 0; m < kMethodsPerClass; ++m) {
      std::string body = "(";
      for (int i = 0; i < kStringsPerMethod; ++i) {
        body += "(const-string \"" + string_name(next++) +
                "\") (move-result-pseudo-object v0) ";
      }
      body += "(return-void))";
      auto* method =
          DexMethod::make_method(name + ".m" + std::to_string(m) + ":()V")
              ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
      method->set_code(assembler::ircode_from_string(body));
      method->get_code()->set_registers_size(1);
      creator.add_method(method);
    }
    classes_to_add.push_back(creator.create());
  }
  store.add_classes(classes_to_add);
  DexStoresVector stores;
  stores.push_back(std::move(store));
  instruction_lowering::normalize_cfg(stores);
  instruction_lowering::run(stores);
  auto& classes = stores[0].get_dexen()[0];
  auto is_string_load = [](const DexInstruction* insn) {
    return insn->opcode() == DOPCODE_CONST_STRING ||
           insn->opcode() == DOPCODE_CONST_STRING_JUMBO;
  };
  auto string_number = [](const DexInstruction* insn) {
    const auto str =
        dynamic_cast<const DexOpcodeString*>(insn)->get_string()->str_copy();
    return static_cast<uint32_t>(std::stoul(str.substr(1)));
  };
  walk::code(classes, [&](DexMethod*, IRCode& code) {
    for (auto& mie : code) {
      if (mie.type == MFLOW_DEX_OPCODE && is_string_load(mie.dex_insn)) {
        const bool starts_jumbo = string_number(mie.dex_insn) % 2 == 0;
        mie.dex_insn->set_opcode(starts_jumbo ? DOPCODE_CONST_STRING_JUMBO
                                              : DOPCODE_CONST_STRING);
      }
    }
  });
  auto temp = redex::make_tmp_dir("fix-jumbos-%%%%-%%%%");
  redex::create_directories(temp.path + "/meta");
  ConfigFiles config(Json::Value(Json::objectValue), temp.path);
  std::unique_ptr<PositionMapper> mapper(
      PositionMapper::make(temp.path + "/positions"));
  const auto dex_path = temp.path + "/classes.dex";
  DexOutput output(
      dex_path.c_str(), &classes, std::make_shared<GatheredTypes>(&classes),
      true, 0, &stores[0].get_name(), 0, DebugInfoKind::NoCustomSymbolication,
      nullptr, config, mapper.get(), nullptr, nullptr);
  output.prepare(SortMode::DEFAULT, {SortMode::DEFAULT}, config, "dex\n035");
  output.write();
  // string_ids_size is the little-endian word at offset 0x38 of the header.
  std::ifstream dex(dex_path, std::ios::binary);
  dex.seekg(0x38);
  uint32_t num_strings = 0;
  dex.read(reinterpret_cast<char*>(&num_strings), sizeof(num_strings));
  ASSERT_GT(num_strings, static_cast<uint32_t>(kStrings));
  const uint32_t first = num_strings - kStrings;
  ASSERT_LT(first, 0x10000u);
  size_t wrong = 0;
  size_t widened_high = 0;
  size_t kept_high = 0;
  size_t narrowed_low = 0;
  size_t kept_low = 0;
  // Writing moved each method's code into its `DexCode`.
  walk::methods(classes, [&](DexMethod* method) {
    for (auto* insn : method->get_dex_code()->get_instructions()) {
      if (!is_string_load(insn)) {
        continue;
      }
      const uint32_t number = string_number(insn);
      const bool started_jumbo = number % 2 == 0;
      const bool needs_jumbo = first + number >= 0x10000;
      const bool is_jumbo = insn->opcode() == DOPCODE_CONST_STRING_JUMBO;
      if (is_jumbo != needs_jumbo) {
        ++wrong;
      } else if (needs_jumbo) {
        ++(started_jumbo ? kept_high : widened_high);
      } else {
        ++(started_jumbo ? narrowed_low : kept_low);
      }
    }
  });
  EXPECT_EQ(wrong, 0u);
  EXPECT_EQ(widened_high + kept_high + narrowed_low + kept_low,
            static_cast<size_t>(kStrings));
  EXPECT_GT(widened_high, 0u);
  EXPECT_GT(kept_high, 0u);
  EXPECT_GT(narrowed_low, 0u);
  EXPECT_GT(kept_low, 0u);
}

class DexIoTest : public RedexTest {
 public:
  DexClasses classes;
  std::string store_name{"classes"};
  std::unique_ptr<PositionMapper> mapper{PositionMapper::make("")};

  std::unique_ptr<DexOutput> make_output(const std::string& filename,
                                         ConfigFiles& config) {
    auto output = std::make_unique<DexOutput>(
        filename.c_str(), &classes, std::make_shared<GatheredTypes>(&classes),
        true, 0, &store_name, 0, DebugInfoKind::NoCustomSymbolication, nullptr,
        config, mapper.get(), nullptr, nullptr);
    output->prepare(SortMode::DEFAULT, {SortMode::DEFAULT}, config, "dex\n035");
    return output;
  }
};

TEST_F(DexIoTest, WritesCompleteDexAndRecordsItsByteCount) {
  auto temp = redex::make_tmp_dir("dex-io-%%%%-%%%%");
  redex::create_directories(temp.path + "/meta");
  ConfigFiles config(Json::Value(Json::objectValue), temp.path);
  const auto filename = temp.path + "/output.dex";
  auto output = make_output(filename, config);
  output->write();
  EXPECT_GT(output->m_stats.num_bytes, 0);
  EXPECT_EQ(redex::file_size(filename), output->m_stats.num_bytes);
}

TEST_F(DexIoTest, WritesJavaLangObjectWithoutSuperclass) {
  // A platform dex such as core-oj defines Object, the one class whose class
  // def has no superclass.
  auto* object_type = type::java_lang_Object();
  ClassCreator object_creator(object_type);
  object_creator.set_access(ACC_PUBLIC);
  object_creator.add_method(
      DexMethod::make_method("Ljava/lang/Object;.hashCode:()I")
          ->make_concrete(ACC_PUBLIC | ACC_NATIVE, /* is_virtual */ true));
  classes.push_back(object_creator.create());
  auto* sub_type = DexType::make_type("LSub;");
  ClassCreator sub_creator(sub_type);
  sub_creator.set_super(object_type);
  classes.push_back(sub_creator.create());

  auto temp = redex::make_tmp_dir("dex-io-%%%%-%%%%");
  redex::create_directories(temp.path + "/meta");
  ConfigFiles config(Json::Value(Json::objectValue), temp.path);
  const auto filename = temp.path + "/output.dex";
  make_output(filename, config)->write();

  delete g_redex;
  g_redex = new RedexContext();
  auto loaded =
      load_classes_from_dex(DexLocation::make_location("dex", filename));
  ASSERT_EQ(loaded.size(), 2u);
  const auto* loaded_object = type_class(type::java_lang_Object());
  ASSERT_NE(loaded_object, nullptr);
  EXPECT_EQ(loaded_object->get_super_class(), nullptr);
  EXPECT_EQ(loaded_object->get_vmethods().size(), 1u);
  const auto* loaded_sub = type_class(DexType::get_type("LSub;"));
  ASSERT_NE(loaded_sub, nullptr);
  EXPECT_EQ(loaded_sub->get_super_class(), type::java_lang_Object());
}

TEST_F(DexIoTest, RejectsMissingSuperclassOfOtherClasses) {
  auto* type = DexType::make_type("LNoSuper;");
  ClassCreator creator(type);
  creator.set_super(type::java_lang_Object());
  auto* cls = creator.create();
  cls->set_super_class(nullptr);
  classes.push_back(cls);

  auto temp = redex::make_tmp_dir("dex-io-%%%%-%%%%");
  redex::create_directories(temp.path + "/meta");
  ConfigFiles config(Json::Value(Json::objectValue), temp.path);
  EXPECT_THROW(make_output(temp.path + "/output.dex", config), RedexException);
}

TEST_F(DexIoTest, RejectsOpenFailureBeforeWritingSymbolFiles) {
  auto temp = redex::make_tmp_dir("dex-io-%%%%-%%%%");
  redex::create_directories(temp.path + "/meta");
  ConfigFiles config(Json::Value(Json::objectValue), temp.path);
  const auto filename = temp.path + "/missing/output.dex";
  auto output = make_output(filename, config);
  EXPECT_THROW(output->write(), RedexException);
  EXPECT_FALSE(redex::exists(config.metafile("redex-full-rename-map.txt")));
}

#ifdef __linux__
TEST_F(DexIoTest, RejectsWriteFailureBeforeWritingSymbolFiles) {
  auto temp = redex::make_tmp_dir("dex-io-%%%%-%%%%");
  redex::create_directories(temp.path + "/meta");
  ConfigFiles config(Json::Value(Json::objectValue), temp.path);
  const std::string filename("/dev/full");
  auto output = make_output(filename, config);
  EXPECT_THROW(output->write(), RedexException);
  EXPECT_FALSE(redex::exists(config.metafile("redex-full-rename-map.txt")));
}
#endif

namespace {

// The annotations_off of each class def of a written dex, by class descriptor.
std::map<std::string, uint32_t> read_annotations_offsets(
    const std::string& filename) {
  std::ifstream input(filename, std::ios::binary);
  const std::vector<char> bytes((std::istreambuf_iterator<char>(input)),
                                std::istreambuf_iterator<char>());
  const auto* data = reinterpret_cast<const uint8_t*>(bytes.data());
  const auto* hdr = reinterpret_cast<const dex_header*>(data);
  DexIdx idx(hdr);
  const auto* class_defs =
      reinterpret_cast<const dex_class_def*>(data + hdr->class_defs_off);
  std::map<std::string, uint32_t> offsets;
  for (uint32_t i = 0; i < hdr->class_defs_size; ++i) {
    offsets.emplace(idx.get_typeidx(class_defs[i].typeidx)->str(),
                    class_defs[i].annotations_off);
  }
  return offsets;
}

DexClass* make_class_with_annotations(
    std::string_view descriptor,
    const std::vector<std::pair<std::string_view, DexAnnotationVisibility>>&
        annotations) {
  ClassCreator creator(DexType::make_type(descriptor));
  creator.set_super(type::java_lang_Object());
  auto* cls = creator.create();
  auto set = std::make_unique<DexAnnotationSet>();
  for (const auto& [type, visibility] : annotations) {
    set->add_annotation(
        std::make_unique<DexAnnotation>(DexType::make_type(type), visibility));
  }
  EXPECT_TRUE(cls->attach_annotation_set(std::move(set)));
  return cls;
}

} // namespace

// D8 writes an empty class annotation set for some classes whose annotations
// are all on members; once a pass removes those members, the class's
// annotation directory holds no annotation. Directories are written in
// increasing order of the share of their annotations that are runtime-visible,
// equal shares in class order. A directory without annotations has no
// runtime-visible one, so here it comes first, followed by the build-visible
// directories in class order. There are 20 of those: an unstable sort can
// reorder that many equal shares (libstdc++ sorts up to 16 elements by
// insertion, which happens to keep them in order).
TEST_F(DexIoTest, WritesAnnotationDirectoryWithoutAnnotationsInDefinedOrder) {
  constexpr size_t num_build_visible = 20;
  classes.push_back(make_class_with_annotations(
      "LRuntimeVisible;", {{"LRuntimeAnno;", DAV_RUNTIME}}));
  classes.push_back(make_class_with_annotations("LEmpty;", {}));
  std::vector<std::string> expected_order{"LEmpty;"};
  for (size_t i = 0; i < num_build_visible; ++i) {
    const auto suffix = std::to_string(i);
    expected_order.push_back("LBuildVisible" + suffix + ";");
    const auto annotation = "LBuildAnno" + suffix + ";";
    classes.push_back(make_class_with_annotations(expected_order.back(),
                                                  {{annotation, DAV_BUILD}}));
  }
  expected_order.emplace_back("LRuntimeVisible;");

  auto temp = redex::make_tmp_dir("dex-io-%%%%-%%%%");
  redex::create_directories(temp.path + "/meta");
  ConfigFiles config(Json::Value(Json::objectValue), temp.path);
  const auto filename = temp.path + "/output.dex";
  make_output(filename, config)->write();

  const auto offsets = read_annotations_offsets(filename);
  ASSERT_EQ(offsets.size(), expected_order.size());
  EXPECT_NE(offsets.at("LEmpty;"), 0u);
  for (size_t i = 1; i < expected_order.size(); ++i) {
    EXPECT_LT(offsets.at(expected_order[i - 1]), offsets.at(expected_order[i]))
        << expected_order[i - 1] << " should come before " << expected_order[i];
  }
}

TEST(DexOutput, checkMethodInstructionSizeLimit) {

  Json::Value json_cfg;
  std::istringstream temp_json(
      "{\"redex\":{\"passes\":[]}, \"instruction_size_bitwidth_limit\": 0}");

  temp_json >> json_cfg;
  json_cfg["instruction_size_bitwidth_limit"] = 16;
  ConfigFiles conf(json_cfg);
  bool described = false;
  EXPECT_NO_THROW(DexOutput::check_method_instruction_size_limit(
      conf, 65536, [&described]() {
        described = true;
        return std::string("method");
      }));
  EXPECT_FALSE(described);
  EXPECT_THROW(DexOutput::check_method_instruction_size_limit(
                   conf,
                   65537,
                   [&described]() {
                     described = true;
                     return std::string("method");
                   }),
               RedexException);
  EXPECT_TRUE(described);
}

TEST(DexOutput, rejectsNegativeSizeWithoutConfiguredLimit) {
  Json::Value json_cfg;
  std::istringstream temp_json(
      "{\"redex\":{\"passes\":[]}, \"instruction_size_bitwidth_limit\": 0}");
  temp_json >> json_cfg;
  ConfigFiles conf(json_cfg);

  bool described = false;
  EXPECT_THROW(DexOutput::check_method_instruction_size_limit(
                   conf,
                   -1,
                   [&described]() {
                     described = true;
                     return std::string("method");
                   }),
               RedexException);
  EXPECT_TRUE(described);
}

namespace {

// With no parameters and a zero start line a program encodes as two uleb128
// header bytes, one byte per line entry, and DBG_END_SEQUENCE.
constexpr size_t kProgramOverhead = 3;

iodi::Plan plan_for(
    const std::vector<uint32_t>& method_sizes,
    const std::vector<uint64_t>& normal_debug_sizes,
    size_t max_inflated_size = iodi::kMaxInflatedSize,
    double program_byte_weight = iodi::kDefaultProgramByteWeight) {
  return iodi::plan_programs(method_sizes, normal_debug_sizes,
                             /*param_size=*/0,
                             /*line_start=*/0,
                             /*requires_iodi_programs=*/true, max_inflated_size,
                             program_byte_weight);
}

// Checks invariants required by the emitter.
void verify_plan(const iodi::Plan& plan,
                 const std::vector<uint32_t>& method_sizes,
                 size_t max_inflated_size = iodi::kMaxInflatedSize) {
  ASSERT_EQ(plan.program_of_method.size(), method_sizes.size());
  ASSERT_LE(plan.first_iodi_index, method_sizes.size());

  std::vector<size_t> users(plan.programs.size(), 0);
  for (size_t i = 0; i < method_sizes.size(); ++i) {
    const auto program_index = plan.program_of_method[i];
    if (i < plan.first_iodi_index || plan.programs.empty()) {
      EXPECT_EQ(program_index, iodi::Plan::kNoProgram) << "method " << i;
      continue;
    }
    ASSERT_LT(program_index, plan.programs.size());
    // A program maps the instruction offsets [0, size) to lines, so it has to
    // be at least as long as every method it serves.
    EXPECT_GE(plan.programs[program_index].size, method_sizes[i])
        << "method " << i;
    users[program_index]++;
  }

  size_t footprint = 0;
  for (size_t i = 0; i < plan.programs.size(); ++i) {
    const auto& program = plan.programs[i];
    // A program nothing points at is dead weight in the dex.
    EXPECT_GT(users[i], 0u) << "program " << i;
    // Inflation is accounted against the methods actually assigned.
    EXPECT_EQ(users[i], program.user_count) << "program " << i;
    const size_t program_footprint = size_t{program.size} * program.user_count;
    // A method above the per-program bound cannot be made to fit, so it gets
    // a program to itself.
    EXPECT_TRUE(program_footprint <= iodi::kMaxBucketInflatedSize ||
                program.user_count == 1)
        << "program " << i;
    footprint += program_footprint;
  }
  EXPECT_EQ(footprint, plan.total_inflated_footprint);
  EXPECT_LE(footprint, max_inflated_size);
}

} // namespace

TEST(IODIPlan, SplitsMethodsThatDoNotShareAProgram) {
  // 5000 * 2 exceeds the per-program bound, so the smaller method cannot be
  // served by the larger method's program.
  const std::vector<uint32_t> method_sizes{5000, 4000};
  const std::vector<uint64_t> normal_debug_sizes{20000, 20000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 5000);
  EXPECT_EQ(plan.programs[0].user_count, 1);
  EXPECT_EQ(plan.programs[1].size, 4000);
  EXPECT_EQ(plan.programs[1].user_count, 1);
  EXPECT_EQ(plan.program_of_method[0], 0);
  EXPECT_EQ(plan.program_of_method[1], 1);
  EXPECT_EQ(plan.total_inflated_footprint, 9000);
  EXPECT_EQ(plan.total_debug_size, 9000 + 2 * kProgramOverhead);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, KeepsEqualSizedProgramsIndependentlyAddressable) {
  // 4000 * 3 exceeds the per-program bound, so two programs of equal size are
  // needed. Each serves its own methods.
  const std::vector<uint32_t> method_sizes{4000, 4000, 4000};
  const std::vector<uint64_t> normal_debug_sizes{20000, 20000, 20000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 4000);
  EXPECT_EQ(plan.programs[0].user_count, 2);
  EXPECT_EQ(plan.programs[1].size, 4000);
  EXPECT_EQ(plan.programs[1].user_count, 1);
  EXPECT_EQ(plan.program_of_method[0], 0);
  EXPECT_EQ(plan.program_of_method[1], 0);
  EXPECT_EQ(plan.program_of_method[2], 1);
  EXPECT_EQ(plan.total_inflated_footprint, 12000);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, GivesAnOversizedMethodItsOwnProgram) {
  const std::vector<uint32_t> method_sizes{
      static_cast<uint32_t>(iodi::kMaxBucketInflatedSize) + 1,
      static_cast<uint32_t>(iodi::kMaxBucketInflatedSize) + 1};
  const std::vector<uint64_t> normal_debug_sizes{100000, 100000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].user_count, 1);
  EXPECT_EQ(plan.programs[1].user_count, 1);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, HandsEqualSizedTrailingUsersToTheNextProgram) {
  // Greedy packing gives the 3000-byte program two users, one of which is a
  // 2000-byte method that the 2000-byte program serves just as well. Both
  // groupings emit the same two program sizes, so they cost the same bytes,
  // but the greedy one inflates that method against 3000 instead of 2000.
  const std::vector<uint32_t> method_sizes{3000, 2000, 2000};
  const std::vector<uint64_t> normal_debug_sizes{20000, 20000, 20000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 3000);
  EXPECT_EQ(plan.programs[0].user_count, 1);
  EXPECT_EQ(plan.programs[1].size, 2000);
  EXPECT_EQ(plan.programs[1].user_count, 2);
  EXPECT_EQ(plan.total_inflated_footprint, 7000);
  // Greedy packing would have cost the same bytes for 8000 entries.
  EXPECT_EQ(plan.total_debug_size, 3000 + 2000 + 2 * kProgramOverhead);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, KeepsAMethodItCanServeWithinTheAggregateLimit) {
  // 255 oversized methods leave 7,937 entries of aggregate budget. Greedy
  // grouping uses 8,000 for the tail; rebalancing uses 7,000 at the same
  // encoded size, so no method needs exclusion.
  std::vector<uint32_t> method_sizes(
      255, static_cast<uint32_t>(iodi::kMaxBucketInflatedSize) + 1);
  method_sizes.insert(method_sizes.end(), {3000, 2000, 2000});
  const std::vector<uint64_t> normal_debug_sizes(method_sizes.size(), 100000);

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 257);
  EXPECT_EQ(plan.programs[255].size, 3000);
  EXPECT_EQ(plan.programs[255].user_count, 1);
  EXPECT_EQ(plan.programs[256].size, 2000);
  EXPECT_EQ(plan.programs[256].user_count, 2);
  EXPECT_EQ(plan.total_inflated_footprint, 255 * 8193 + 7000);
  EXPECT_EQ(
      plan.total_debug_size,
      255 * (8193 + kProgramOverhead) + 3000 + 2000 + 2 * kProgramOverhead);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, RejectsSuffixesThatExceedTheAggregateLimit) {
  // Dropping the first method lets the second absorb both remaining methods,
  // which raises the footprint from 6544 to 7362. The cheaper suffix is
  // therefore the unsafe one, and the plan has to keep the full range.
  const std::vector<uint32_t> method_sizes{2863, 2454, 409, 409};
  const std::vector<uint64_t> normal_debug_sizes{1, 9000, 9000, 9000};
  constexpr size_t kMaxInflatedSize = 7000;

  auto plan = plan_for(method_sizes, normal_debug_sizes, kMaxInflatedSize);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 2863);
  EXPECT_EQ(plan.programs[0].user_count, 2);
  EXPECT_EQ(plan.programs[1].size, 409);
  EXPECT_EQ(plan.programs[1].user_count, 2);
  EXPECT_EQ(plan.total_inflated_footprint, 6544);
  verify_plan(plan, method_sizes, kMaxInflatedSize);
}

TEST(IODIPlan, ExcludesMethodsThatCostMoreThanTheirDebugInfo) {
  const std::vector<uint32_t> method_sizes{8000, 100, 100, 100};
  const std::vector<uint64_t> normal_debug_sizes{5, 5000, 5000, 5000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 1);
  ASSERT_EQ(plan.programs.size(), 1);
  EXPECT_EQ(plan.programs[0].size, 100);
  EXPECT_EQ(plan.programs[0].user_count, 3);
  EXPECT_EQ(plan.total_inflated_footprint, 300);
  EXPECT_EQ(plan.total_debug_size, 5 + 100 + kProgramOverhead);
  // At the default weight the planner's cost is the bytes it writes.
  EXPECT_DOUBLE_EQ(plan.cost, plan.total_debug_size);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, KeepsALargeMethodOnIODIWhenProgramBytesWeighLess) {
  // The 8000-unit method needs a program of its own: 8003 bytes against 5
  // bytes of normal debug info. Weighed at 0.0005, those 8003 bytes cost
  // about 4, less than the 5 they replace, so the method stays on IODI.
  const std::vector<uint32_t> method_sizes{8000, 100, 100, 100};
  const std::vector<uint64_t> normal_debug_sizes{5, 5000, 5000, 5000};
  constexpr double kWeight = 0.0005;

  auto plan = plan_for(method_sizes, normal_debug_sizes, iodi::kMaxInflatedSize,
                       kWeight);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 8000);
  EXPECT_EQ(plan.programs[0].user_count, 1);
  EXPECT_EQ(plan.programs[1].size, 100);
  EXPECT_EQ(plan.programs[1].user_count, 3);
  EXPECT_EQ(plan.total_debug_size,
            8000 + kProgramOverhead + 100 + kProgramOverhead);
  EXPECT_DOUBLE_EQ(plan.cost, kWeight * plan.total_debug_size);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, StillExcludesAMethodWhoseWeighedProgramCostsMore) {
  // At 0.001 the same program costs about 8, more than the 5 bytes of normal
  // debug info, so the method keeps its normal debug info.
  const std::vector<uint32_t> method_sizes{8000, 100, 100, 100};
  const std::vector<uint64_t> normal_debug_sizes{5, 5000, 5000, 5000};
  constexpr double kWeight = 0.001;

  auto plan = plan_for(method_sizes, normal_debug_sizes, iodi::kMaxInflatedSize,
                       kWeight);

  EXPECT_EQ(plan.first_iodi_index, 1);
  EXPECT_EQ(plan.total_debug_size, 5 + 100 + kProgramOverhead);
  EXPECT_DOUBLE_EQ(plan.cost, 5 + kWeight * (100 + kProgramOverhead));
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, LowerWeightsMoveMoreLargeMethodsOntoIODI) {
  // Mid-sized methods whose programs serve few users, as in apps whose large
  // methods cannot share. Plans that keep the first k methods on normal debug
  // info cost, for weight w:
  //   k = 2: 300 + 400 + 203 w    k = 1: 300 + 1503 w    k = 0: 3206 w
  // (the 3000-unit program also serves the 1500-unit method at k = 0).
  const std::vector<uint32_t> method_sizes{3000, 1500, 200, 200};
  const std::vector<uint64_t> normal_debug_sizes{300, 400, 500, 500};

  auto as_written = plan_for(method_sizes, normal_debug_sizes);
  EXPECT_EQ(as_written.first_iodi_index, 2);
  EXPECT_EQ(as_written.total_debug_size, 300 + 400 + 200 + kProgramOverhead);
  EXPECT_DOUBLE_EQ(as_written.cost, as_written.total_debug_size);
  verify_plan(as_written, method_sizes);

  auto quarter =
      plan_for(method_sizes, normal_debug_sizes, iodi::kMaxInflatedSize, 0.25);
  EXPECT_EQ(quarter.first_iodi_index, 1);
  ASSERT_EQ(quarter.programs.size(), 1);
  EXPECT_EQ(quarter.programs[0].size, 1500);
  EXPECT_EQ(quarter.programs[0].user_count, 3);
  EXPECT_DOUBLE_EQ(quarter.cost, 300 + 0.25 * (1500 + kProgramOverhead));
  verify_plan(quarter, method_sizes);

  auto tenth =
      plan_for(method_sizes, normal_debug_sizes, iodi::kMaxInflatedSize, 0.1);
  EXPECT_EQ(tenth.first_iodi_index, 0);
  EXPECT_EQ(tenth.total_debug_size,
            3000 + kProgramOverhead + 200 + kProgramOverhead);
  verify_plan(tenth, method_sizes);
}

TEST(IODIPlan, KeepsTheAggregateLimitWhenProgramsAreFree) {
  // Programs cost nothing at weight 0, yet the full range inflates past the
  // limit, so the largest method still falls back to normal debug info.
  const std::vector<uint32_t> method_sizes{6000, 2000, 2000};
  const std::vector<uint64_t> normal_debug_sizes{9000, 9000, 9000};
  constexpr size_t kMaxInflatedSize = 7000;

  auto plan = plan_for(method_sizes, normal_debug_sizes, kMaxInflatedSize,
                       /*program_byte_weight=*/0);

  EXPECT_EQ(plan.first_iodi_index, 1);
  ASSERT_EQ(plan.programs.size(), 1);
  EXPECT_EQ(plan.programs[0].user_count, 2);
  EXPECT_EQ(plan.total_inflated_footprint, 4000);
  EXPECT_DOUBLE_EQ(plan.cost, 9000);
  verify_plan(plan, method_sizes, kMaxInflatedSize);
}

TEST(IODIPlan, RejectsNegativeOrNonFiniteWeights) {
  const std::vector<uint32_t> method_sizes{100};
  const std::vector<uint64_t> normal_debug_sizes{50};

  for (double weight : {-0.5, std::numeric_limits<double>::infinity(),
                        std::numeric_limits<double>::quiet_NaN()}) {
    EXPECT_THROW(plan_for(method_sizes, normal_debug_sizes,
                          iodi::kMaxInflatedSize, weight),
                 RedexException)
        << weight;
  }
}

TEST(IODIPlan, OptsOutWhenProgramsCostMoreThanNormalDebugInfo) {
  const std::vector<uint32_t> method_sizes{100, 100};
  const std::vector<uint64_t> normal_debug_sizes{5, 5};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 2);
  EXPECT_TRUE(plan.programs.empty());
  EXPECT_EQ(plan.total_inflated_footprint, 0);
  EXPECT_EQ(plan.total_debug_size, 10);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, CostsTheEncodedProgramHeader) {
  // A layered program starts at line 1 << 28, whose uleb128 takes 5 bytes, and
  // carries one byte for each of the two absent parameter names.
  const std::vector<uint32_t> method_sizes{100, 100};
  const std::vector<uint64_t> normal_debug_sizes{20000, 20000};

  auto plan = iodi::plan_programs(method_sizes, normal_debug_sizes,
                                  /*param_size=*/2,
                                  /*line_start=*/1u << 28,
                                  /*requires_iodi_programs=*/true);

  ASSERT_EQ(plan.programs.size(), 1);
  EXPECT_EQ(plan.programs[0].encoded_size, 5 + 1 + 2 + 100 + 1);
  EXPECT_EQ(plan.total_debug_size, plan.programs[0].encoded_size);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, DoesNotFilterWhenNoProgramIsEmitted) {
  const std::vector<uint32_t> method_sizes{
      static_cast<uint32_t>(iodi::kMaxInflatedSize) + 1};
  const std::vector<uint64_t> normal_debug_sizes{7};

  auto plan = iodi::plan_programs(method_sizes, normal_debug_sizes,
                                  /*param_size=*/0,
                                  /*line_start=*/0,
                                  /*requires_iodi_programs=*/false);

  EXPECT_EQ(plan.first_iodi_index, 0);
  EXPECT_TRUE(plan.programs.empty());
  EXPECT_EQ(plan.total_inflated_footprint, 0);
  EXPECT_EQ(plan.total_debug_size, 0);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, ExhaustedCandidatesFallBackToNormalDebugInfo) {
  const std::vector<uint32_t> method_sizes{
      static_cast<uint32_t>(iodi::kMaxInflatedSize) + 1};
  const std::vector<uint64_t> normal_debug_sizes{7};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 1);
  EXPECT_TRUE(plan.programs.empty());
  EXPECT_EQ(plan.total_debug_size, 7);
  verify_plan(plan, method_sizes);
}

namespace {

iodi::SparsePlan sparse_plan_for(
    const std::vector<iodi::SparseCandidate>& candidates,
    size_t max_inflated_size = iodi::kMaxInflatedSize) {
  return iodi::plan_sparse_programs(candidates, /*param_size=*/0,
                                    /*line_start=*/0, max_inflated_size);
}

std::vector<uint32_t> every_offset_below(uint32_t end) {
  std::vector<uint32_t> offsets(end);
  std::iota(offsets.begin(), offsets.end(), 0);
  return offsets;
}

} // namespace

TEST(IODIPlan, SharesASparseProgramAcrossTheUsersBoundaries) {
  const std::vector<iodi::SparseCandidate> candidates{{{0, 1000, 3000}, 40},
                                                      {{0, 2000}, 30}};

  const auto plan = sparse_plan_for(candidates);

  ASSERT_EQ(plan.programs.size(), 1);
  const auto& program = plan.programs.front();
  EXPECT_EQ(program.users, (std::vector<size_t>{0, 1}));
  EXPECT_EQ(program.boundaries, (std::vector<uint32_t>{0, 1000, 2000, 3000}));
  // Each 1000-offset gap is one advance step of 7 bytes: two opcodes with
  // two-byte operands and the entry. Add the 2-byte header, the entry at
  // offset 0 and DBG_END_SEQUENCE.
  EXPECT_EQ(program.entries, 4);
  EXPECT_EQ(program.encoded_size, 25);
  EXPECT_EQ(plan.total_inflated_footprint, 8);
  EXPECT_EQ(plan.total_encoded_size, 25);
  EXPECT_EQ(plan.saved_size, 70 - 25);
}

TEST(IODIPlan, LeavesALoneMethodOnNormalDebugInfo) {
  const auto plan = sparse_plan_for({{{0, 1000}, 100}});

  EXPECT_TRUE(plan.programs.empty());
  EXPECT_EQ(plan.saved_size, 0);
}

TEST(IODIPlan, KeepsNormalDebugInfoWhenTheSparseProgramCostsMore) {
  const auto plan = sparse_plan_for({{{0, 1000}, 5}, {{0, 2000}, 5}});

  EXPECT_TRUE(plan.programs.empty());
  EXPECT_EQ(plan.total_inflated_footprint, 0);
}

TEST(IODIPlan, StartsANewSparseProgramAtThePerProgramBound) {
  // Two users of 3000 entries inflate 6000, within the bound; a third would
  // inflate 9000. The third, alone, keeps its normal debug info.
  const auto boundaries = every_offset_below(3000);
  const auto plan = sparse_plan_for(
      {{boundaries, 5000}, {boundaries, 5000}, {boundaries, 5000}});

  ASSERT_EQ(plan.programs.size(), 1);
  EXPECT_EQ(plan.programs.front().users, (std::vector<size_t>{0, 1}));
  EXPECT_EQ(plan.programs.front().entries, 3000);
  EXPECT_EQ(plan.total_inflated_footprint, 6000);
  EXPECT_EQ(plan.saved_size, 10000 - plan.programs.front().encoded_size);
}

TEST(IODIPlan, KeepsSparseProgramsWithinTheInflationLeft) {
  const std::vector<iodi::SparseCandidate> candidates{{{0, 1000, 3000}, 40},
                                                      {{0, 2000}, 30}};

  EXPECT_TRUE(
      sparse_plan_for(candidates, /*max_inflated_size=*/7).programs.empty());
  EXPECT_EQ(
      sparse_plan_for(candidates, /*max_inflated_size=*/8).programs.size(), 1);
}

TEST(IODIPlan, StopsGrowingASparseGroupAtTheInflationLeft) {
  // Three users of 1000 entries would inflate 3000, more than the 2500 left;
  // the group stops at two, which fit, rather than failing as three.
  const auto boundaries = every_offset_below(1000);
  const auto plan = sparse_plan_for(
      {{boundaries, 2000}, {boundaries, 2000}, {boundaries, 2000}},
      /*max_inflated_size=*/2500);

  ASSERT_EQ(plan.programs.size(), 1);
  EXPECT_EQ(plan.programs.front().users, (std::vector<size_t>{0, 1}));
  EXPECT_EQ(plan.total_inflated_footprint, 2000);
}

TEST(IODIPlan, StepsOverEachGapWithTheShorterEncoding) {
  // Line entries cost a byte per 10 offsets; the advance step costs 5 bytes
  // up to a gap of 63 and emits one entry. From 41 to 50 the bytes tie and
  // the single entry decides; above 50 the advance step is shorter.
  EXPECT_FALSE(iodi::sparse_gap_uses_advance(1));
  EXPECT_FALSE(iodi::sparse_gap_uses_advance(iodi::kMaxSparseStep));
  EXPECT_FALSE(iodi::sparse_gap_uses_advance(40));
  EXPECT_TRUE(iodi::sparse_gap_uses_advance(41));
  EXPECT_TRUE(iodi::sparse_gap_uses_advance(1000));

  const auto plan = sparse_plan_for({{{0, 25}, 100}, {{0, 25}, 100}});
  ASSERT_EQ(plan.programs.size(), 1);
  // A 25-offset gap is three line entries of one byte each.
  EXPECT_EQ(plan.programs.front().entries, 4);
  EXPECT_EQ(plan.programs.front().encoded_size, 7);
}

TEST(IODIPlan, RejectsSparseBoundariesThatDoNotAscendFromZero) {
  for (const auto& boundaries :
       {std::vector<uint32_t>{}, std::vector<uint32_t>{5},
        std::vector<uint32_t>{0, 7, 7}, std::vector<uint32_t>{0, 9, 3}}) {
    EXPECT_THROW(sparse_plan_for({{boundaries, 100}}), RedexException);
  }
}

class CallSiteOrderTest : public RedexTest {};

// Call sites and method handles are numbered in the order the code first refers
// to them, wherever they lie in memory. Here the call sites are equal in
// content, as are their bootstrap method handles, and they lie in memory in the
// reverse of the order the code refers to them. The first one is referred to
// again at the end.
TEST_F(CallSiteOrderTest, NumbersCallSitesAndHandlesInReferenceOrder) {
  auto* bootstrap = DexMethod::make_method(
      "LBoot;.bootstrap:(Ljava/lang/invoke/MethodHandles$Lookup;"
      "Ljava/lang/String;Ljava/lang/invoke/MethodType;)"
      "Ljava/lang/invoke/CallSite;");
  // The elements of a vector lie in memory in increasing address order.
  constexpr size_t n = 3;
  std::vector<std::optional<DexMethodHandle>> handles(n);
  std::vector<std::optional<DexCallSite>> callsites(n);
  std::vector<DexCallSite*> referenced;
  for (size_t i = 0; i < n; ++i) {
    const auto slot = n - 1 - i;
    auto& handle =
        handles[slot].emplace(METHOD_HANDLE_TYPE_INVOKE_STATIC, bootstrap);
    referenced.push_back(&callsites[slot].emplace(
        &handle, DexString::make_string("run"), DexProto::make_proto("()V"),
        std::vector<std::unique_ptr<DexEncodedValue>>()));
  }
  referenced.push_back(referenced.front());
  auto* method =
      DexMethod::make_method("LCallSites;.run:()V")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, std::make_unique<IRCode>(),
                          /* is_virtual */ false);
  auto* code = method->get_code();
  for (auto* callsite : referenced) {
    code->push_back(
        (new IRInstruction(OPCODE_INVOKE_CUSTOM))->set_callsite(callsite));
  }
  code->push_back(new IRInstruction(OPCODE_RETURN_VOID));
  ClassCreator creator(DexType::make_type("LCallSites;"));
  creator.set_super(type::java_lang_Object());
  creator.add_method(method);
  DexClasses classes{creator.create()};

  auto dodx = GatheredTypes(&classes).get_dodx();
  EXPECT_EQ(dodx.callsitesize(), n);
  for (size_t i = 0; i < n; ++i) {
    EXPECT_EQ(dodx.callsiteidx(referenced[i]), i);
    EXPECT_EQ(dodx.methodhandleidx(referenced[i]->method_handle()), i);
  }
}

class ColdstartStringsTest : public RedexTest {
 public:
  void SetUp() override {
    g_redex->set_sb_interaction_index({{"Other", 0}, {"ColdStart", 1}});
  }
};

// `blocks` is not in the method profile, so only its blocks count: the one
// whose ColdStart value is positive and appears in at least the default 10% of
// the samples, not the one below that cut-off nor the one that is hot only in
// another interaction. `profiled` meets the cut-off and `rare` does not.
// Methods are visited in class order, so `blocks` comes first. The literals of
// cold-start code come before the type name `profiled` references first. A
// field or method ref brings its class, its type or proto types, and its name.
TEST_F(ColdstartStringsTest, PutsColdStartStringsFirstInReferenceOrder) {
  ClassCreator creator(DexType::make_type("LColdStrings;"));
  creator.set_super(type::java_lang_Object());
  auto make = [&](const std::string& name, const std::string& body) {
    auto* method = DexMethod::make_method("LColdStrings;." + name)
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
    method->set_code(assembler::ircode_from_string(body));
    creator.add_method(method);
    return method;
  };
  make("blocks:(Z)V", R"(
    (
      (load-param v1)
      (.src_block "LColdStrings;.blocks:(Z)V" 0 (1.0 50.0) (1.0 50.0))
      (if-eqz v1 :rare)
      (.src_block "LColdStrings;.blocks:(Z)V" 1 (0.0 0.0) (1.0 50.0))
      (const-string "b_hot")
      (move-result-pseudo-object v0)
      (return-void)
      (:rare)
      (.src_block "LColdStrings;.blocks:(Z)V" 2 (1.0 50.0) (1.0 5.0))
      (const-string "b_rare")
      (move-result-pseudo-object v0)
      (if-eqz v1 :cold)
      (.src_block "LColdStrings;.blocks:(Z)V" 3 (0.0 0.0) (0.0 0.0))
      (return-void)
      (:cold)
      (.src_block "LColdStrings;.blocks:(Z)V" 4 (1.0 50.0) (0.0 0.0))
      (const-string "b_cold")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");
  auto* profiled = make("profiled:()V", R"(
    (
      (new-instance "LColdName;")
      (move-result-pseudo-object v1)
      (const-string "p_second")
      (move-result-pseudo-object v0)
      (const-string "p_first")
      (move-result-pseudo-object v0)
      (sget-object "LColdCallee;.field:Ljava/lang/String;")
      (move-result-pseudo-object v0)
      (invoke-static () "LColdCallee;.callee:()I")
      (return-void)
    )
  )");
  auto* rare = make("rare:()V", R"(
    (
      (const-string "rare")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");
  DexClasses classes{creator.create()};

  ConfigFiles config{Json::Value(Json::objectValue)};
  config.parse_global_config();
  method_profiles::Stats profiled_stats;
  profiled_stats.appear_percent = 50;
  method_profiles::Stats rare_stats;
  rare_stats.appear_percent = 5;
  config.get_method_profiles() = method_profiles::MethodProfiles::initialize(
      method_profiles::COLD_START,
      {{profiled, profiled_stats}, {rare, rare_stats}});

  // Dex output sees the code lowered to dex instructions.
  for (auto* m : classes[0]->get_dmethods()) {
    instruction_lowering::lower(m);
  }
  GatheredTypes gtypes(&classes);
  gtypes.set_config(&config);
  auto order = gtypes.get_coldstart_strings_first_emitlist();

  std::vector<const DexString*> expected_prefix{
      DexString::get_string("b_hot"),
      DexString::get_string("p_second"),
      DexString::get_string("p_first"),
      DexString::get_string("LColdName;"),
      DexString::get_string("LColdCallee;"),
      DexString::get_string("Ljava/lang/String;"),
      DexString::get_string("field"),
      DexString::get_string("I"),
      DexString::get_string("callee")};
  ASSERT_GE(order.size(), expected_prefix.size());
  EXPECT_EQ(std::vector<const DexString*>(
                order.begin(), order.begin() + expected_prefix.size()),
            expected_prefix);
  EXPECT_TRUE(std::is_sorted(order.begin() + expected_prefix.size(),
                             order.end(), compare_dexstrings));
  for (const auto* s : {"b_rare", "b_cold", "rare"}) {
    EXPECT_NE(std::find(order.begin() + expected_prefix.size(), order.end(),
                        DexString::get_string(s)),
              order.end())
        << s;
  }
}

class ClassRenameMapTest : public RedexTest {
 protected:
  // Applies the names from the optional input map `map_text`, as
  // `redex-all` does, then returns the class rename map of `classes`. A
  // stale entry is on disk beforehand, so the comparison catches a writer
  // that appends instead of replacing.
  static std::string write_map(const Scope& classes,
                               const std::optional<std::string>& map_text,
                               bool use_new_rename_map = false) {
    auto temp = redex::make_tmp_dir("class-rename-map-%%%%-%%%%");
    redex::create_directories(temp.path + "/meta");
    Json::Value json(Json::objectValue);
    if (map_text) {
      const auto map_path = temp.path + "/mapping.txt";
      std::ofstream(map_path) << *map_text;
      json["proguard_map"] = map_path;
      json["use_new_rename_map"] = use_new_rename_map;
    }
    ConfigFiles config(json, temp.path);
    const auto filename = config.metafile("redex-class-rename-map.txt");
    std::ofstream(filename) << "com.foo.Stale -> com.foo.Stale:\n";
    apply_deobfuscated_names({classes}, config.get_proguard_map());
    write_class_rename_map(config, classes);
    std::ifstream input(filename, std::ios::binary);
    std::ostringstream bytes;
    bytes << input.rdbuf();
    return bytes.str();
  }

  // A class with an `int x` field and a `void run()` method.
  static DexClass* make_class(const std::string& name) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_field(
        DexField::make_field(name + ".x:I")->make_concrete(ACC_PUBLIC));
    auto* method = DexMethod::make_method(name + ".run:()V")
                       ->make_concrete(ACC_PUBLIC, true);
    method->set_code(assembler::ircode_from_string(
        "((load-param-object v0) (return-void))"));
    creator.add_method(method);
    return creator.create();
  }
};

// The stale map is gone, and the classes appear in the given order. The class
// that the ProGuard map names (`p.a`) gets that map's entry, with its `14:14`
// line range. The other class keeps its dex name on both sides, and its
// generated `run()` line has no range.
TEST_F(ClassRenameMapTest, CopiesProguardEntriesAndWritesTheOthers) {
  auto* unmapped = make_class("Lcom/foo/Synthetic;");
  auto* mapped = make_class("Lp/a;");
  const std::string entry =
      "com.foo.Greeter -> p.a:\n"
      "    int count -> x\n"
      "    14:14:void run() -> run\n";

  EXPECT_EQ(write_map({unmapped, mapped}, "# compiler: R8\n" + entry),
            "com.foo.Synthetic -> com.foo.Synthetic:\n"
            "    int x -> x\n"
            "    void run() -> run\n" +
                entry);
}

// Without a ProGuard map file there is no entry to copy. A map in Redex's own
// format still gives `com.foo.Orig -> p.b:`; with no input map, the entry is
// `p.b -> p.b:`.
TEST_F(ClassRenameMapTest, WritesEveryClassWithoutAProguardMapFile) {
  auto* cls = make_class("Lp/b;");

  EXPECT_EQ(write_map({cls}, std::nullopt),
            "p.b -> p.b:\n"
            "    int x -> x\n"
            "    void run() -> run\n");
  EXPECT_EQ(write_map({cls}, "type Lcom/foo/Orig; -> Lp/b;\n",
                      /* use_new_rename_map */ true),
            "com.foo.Orig -> p.b:\n"
            "    int x -> x\n"
            "    void run() -> run\n");
}
