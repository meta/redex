/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <set>
#include <sstream>
#include <string>

#include "JarLoader.h"
#include "JavaLibrarySummaries.h"
#include "LibrarySummaries.h"
#include "RedexException.h"
#include "RedexTest.h"

using namespace library_summaries;

namespace {

// Every top-level entry of `text`, as its method descriptor, read without the
// loader, so that a test notices entries the loader drops.
std::vector<std::string> entry_methods(std::string_view text) {
  std::istringstream input{std::string(text)};
  sparta::s_expr_istream s_exprs(input);
  std::vector<std::string> methods;
  while (s_exprs.good()) {
    sparta::s_expr expr;
    s_exprs >> expr;
    if (s_exprs.eoi()) {
      break;
    }
    methods.push_back(expr[0].get_string());
  }
  return methods;
}

LibrarySummaries load(const std::string& text) {
  std::istringstream input{text};
  return LibrarySummaries(input, java_modeled_classes());
}

} // namespace

class LibrarySummariesTest : public RedexTest {
 protected:
  void SetUp() override {
    // Check the summaries against the JDK classes of the Android SDK jar.
    ASSERT_TRUE(
        load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
    m_hash_set = DexType::get_type("Ljava/util/HashSet;");
    m_array_list = DexType::get_type("Ljava/util/ArrayList;");
    m_linked_list = DexType::get_type("Ljava/util/LinkedList;");
    m_tree_set = DexType::get_type("Ljava/util/TreeSet;");
  }

  const DexType* m_hash_set{nullptr};
  const DexType* m_array_list{nullptr};
  const DexType* m_linked_list{nullptr};
  const DexType* m_tree_set{nullptr};
};

TEST_F(LibrarySummariesTest, everyJavaSummaryLoadsAndFitsItsMethod) {
  auto summaries = LibrarySummaries::load_java();

  EXPECT_EQ(summaries.size(), entry_methods(java_library_summaries()).size());
}

TEST_F(LibrarySummariesTest, summaryRoundTripsThroughText) {
  const std::string text =
      "((insert (elem (arg #0)) (arg #1)) "
      "(compare (arg #1) (key (arg #0))) "
      "(instance-of (arg #1) \"Ljava/util/List;\") (observe (val (arg #0))) "
      "(inert (array (arg #2))) (return (val (arg #0))) "
      "(return (view (arg #0) (elem key (fill val)) (key entries))) "
      "(return (fresh (elem (arg #1)))))";
  std::istringstream input{text};
  sparta::s_expr_istream s_exprs(input);
  sparta::s_expr expr;
  s_exprs >> expr;

  auto summary = Summary::from_s_expr(expr);

  Summary expected;
  expected.inserts = {{{0, Slot::kElem}, {1, std::nullopt}}};
  expected.compares = {{{1, std::nullopt}, {0, Slot::kKey}}};
  expected.instance_ofs = {
      {{1, std::nullopt}, DexType::get_type("Ljava/util/List;")}};
  expected.observes = {{0, Slot::kVal}};
  expected.inerts = {{2, Slot::kArray}};
  expected.returns = {{0, Slot::kVal}};
  expected.returned_views = {{0,
                              {{Slot::kElem, Slot::kKey, {Slot::kVal}},
                               {Slot::kKey, std::nullopt, {}}}}};
  expected.returned_fresh = {{{{Slot::kElem, {1, std::nullopt}}}}};
  EXPECT_EQ(summary, expected);
  EXPECT_EQ(Summary::from_s_expr(to_s_expr(summary)), summary);
}

// `equals` of a list, a set, a map or a map entry tests whether its argument
// is of the same kind before it reads the argument's contents through that
// type's methods. For example, `entry.equals(o)` is false whenever `o` is not a
// `Map.Entry`.
TEST_F(LibrarySummariesTest, collectionEqualsSummariesTestTheirArgumentType) {
  auto summaries = LibrarySummaries::load_java();
  for (const auto& [method, type] :
       std::vector<std::pair<std::string, std::string>>{
           {"Ljava/util/AbstractList;", "Ljava/util/List;"},
           {"Ljava/util/AbstractSet;", "Ljava/util/Set;"},
           {"Ljava/util/AbstractMap;", "Ljava/util/Map;"},
           {"Ljava/util/Map$Entry;", "Ljava/util/Map$Entry;"},
       }) {
    const auto* summary = summaries.find(
        DexMethod::get_method(method + ".equals:(Ljava/lang/Object;)Z"));
    ASSERT_NE(summary, nullptr) << method;
    const std::vector<InstanceOf> expected{
        {{1, std::nullopt}, DexType::get_type(type)}};
    EXPECT_EQ(summary->instance_ofs, expected) << method;
  }
}

TEST_F(LibrarySummariesTest, testedTypesListTheInstanceOfTypes) {
  auto summaries = LibrarySummaries::load_java();

  std::set<std::string> tested;
  for (const auto* type : summaries.tested_types()) {
    tested.insert(type->str_copy());
  }
  EXPECT_EQ(tested,
            (std::set<std::string>{"Ljava/util/List;", "Ljava/util/Map$Entry;",
                                   "Ljava/util/Map;", "Ljava/util/Set;"}));
}

TEST_F(LibrarySummariesTest, virtualLookupStartsAtTheReceiverClass) {
  auto summaries = LibrarySummaries::load_java();
  auto* set_add =
      DexMethod::make_method("Ljava/util/Set;.add:(Ljava/lang/Object;)Z");
  auto* collection_add = DexMethod::make_method(
      "Ljava/util/Collection;.add:(Ljava/lang/Object;)Z");
  auto* list_add =
      DexMethod::make_method("Ljava/util/List;.add:(Ljava/lang/Object;)Z");

  // A HashSet follows `Collection.add`, which compares on add. An ArrayList
  // reached through `Collection` follows `List.add`, which does not. So does a
  // LinkedList, whose `Queue.add` summary agrees with `List.add`.
  EXPECT_EQ(summaries.find_virtual(set_add, m_hash_set),
            summaries.find(collection_add));
  EXPECT_EQ(*summaries.find_virtual(collection_add, m_array_list),
            *summaries.find(list_add));
  EXPECT_EQ(*summaries.find_virtual(collection_add, m_linked_list),
            *summaries.find(list_add));
  // When the caller knows that the receiver keeps the contract, it passes
  // null, and lookup starts at `Collection`, the type this call names.
  EXPECT_EQ(summaries.find_virtual(collection_add, nullptr),
            summaries.find(collection_add));
}

TEST_F(LibrarySummariesTest, unmodeledClassHasNoSummary) {
  auto summaries = LibrarySummaries::load_java();
  auto* collection_add = DexMethod::make_method(
      "Ljava/util/Collection;.add:(Ljava/lang/Object;)Z");

  // A TreeSet compares by its comparator or natural order, which the
  // `Collection.add` summary does not describe.
  EXPECT_EQ(summaries.find_virtual(collection_add, m_tree_set), nullptr);
}

TEST_F(LibrarySummariesTest, virtualLookupFindsASuperclassSummary) {
  auto summaries = LibrarySummaries::load_java();
  auto* object_to_string = DexMethod::make_method(
      "Ljava/lang/Object;.toString:()Ljava/lang/String;");

  const auto* summary = summaries.find_virtual(object_to_string, m_hash_set);

  ASSERT_NE(summary, nullptr);
  const std::vector<Value> expected{{0, Slot::kElem}};
  EXPECT_EQ(summary->observes, expected);
}

TEST_F(LibrarySummariesTest, summaryOfUndeclaredMethodIsSkipped) {
  auto* undeclared = DexMethod::make_method(
      "Ljava/util/HashSet;.frobnicate:(Ljava/lang/Object;)V");

  auto summaries = load(
      "(\"Ljava/util/HashSet;.frobnicate:(Ljava/lang/Object;)V\" "
      "((inert (arg #0)) (inert (arg #1))))");

  EXPECT_EQ(summaries.find(undeclared), nullptr);
  EXPECT_EQ(summaries.size(), 0);
}

TEST_F(LibrarySummariesTest, malformedSummariesAreRejected) {
  // An unknown effect.
  EXPECT_THROW(load("(\"Ljava/util/Collection;.size:()I\" ((size (arg #0))))"),
               RedexException);
  // A reference argument that no effect names.
  EXPECT_THROW(
      load("(\"Ljava/util/Collection;.contains:(Ljava/lang/Object;)Z\" "
           "((inert (arg #0))))"),
      RedexException);
  // An argument that does not exist.
  EXPECT_THROW(load("(\"Ljava/util/Collection;.size:()I\" ((inert (arg #1))))"),
               RedexException);
  // A primitive argument as a value.
  EXPECT_THROW(load("(\"Ljava/util/List;.get:(I)Ljava/lang/Object;\" "
                    "((inert (arg #0)) (return (arg #1))))"),
               RedexException);
  // The array slot of a value that is not an array.
  EXPECT_THROW(load("(\"Ljava/util/Collection;.size:()I\" "
                    "((inert (array (arg #0)))))"),
               RedexException);
  // A collection slot of a returned array.
  EXPECT_THROW(load("(\"Ljava/util/Collection;.toArray:()[Ljava/lang/Object;\" "
                    "((return (fresh (elem (arg #0))))))"),
               RedexException);
  // A result of a void method.
  EXPECT_THROW(
      load("(\"Ljava/util/Collection;.clear:()V\" ((return (arg #0))))"),
      RedexException);
  // A type test against a primitive type.
  EXPECT_THROW(
      load("(\"Ljava/util/Collection;.contains:(Ljava/lang/Object;)Z\" "
           "((inert (arg #0)) (instance-of (arg #1) \"I\")))"),
      RedexException);
  // An insertion into a value rather than a slot.
  EXPECT_THROW(load("(\"Ljava/util/Collection;.add:(Ljava/lang/Object;)Z\" "
                    "((insert (arg #0) (arg #1))))"),
               RedexException);
  // A view that fills a slot its base does not have.
  EXPECT_THROW(load("(\"Ljava/util/Collections;.newSetFromMap:"
                    "(Ljava/util/Map;)Ljava/util/Set;\" "
                    "((return (view (arg #0) (elem key (fill array))))))"),
               RedexException);
  // A fill clause that names no slot.
  EXPECT_THROW(load("(\"Ljava/util/Collections;.newSetFromMap:"
                    "(Ljava/util/Map;)Ljava/util/Set;\" "
                    "((return (view (arg #0) (elem key (fill))))))"),
               RedexException);
  // Two summaries of one method.
  EXPECT_THROW(load("(\"Ljava/util/Collection;.size:()I\" ((inert (arg #0))))\n"
                    "(\"Ljava/util/Collection;.size:()I\" ((inert (arg #0))))"),
               RedexException);
}
