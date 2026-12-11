/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "Walkers.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <mutex>
#include <string>
#include <thread>
#include <utility>
#include <vector>

#include <gmock/gmock.h>

#include "Creators.h"
#include "DexAnnotation.h"
#include "IRAssembler.h"
#include "RedexTest.h"
#include "Show.h"

struct WalkersTest : public RedexTest {};

TEST_F(WalkersTest, accumlate) {
  ClassCreator cc(DexType::make_type("LFoo;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(DexMethod::make_method("LFoo;.bar:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  cc.add_method(DexMethod::make_method("LFoo;.baz:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  cc.add_method(DexMethod::make_method("LFoo;.qux:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  cc.add_method(DexMethod::make_method("LFoo;.quux:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));

  using StringSet = std::unordered_set<std::string>;
  constexpr size_t num_threads = 2;
  Scope scope{cc.create()};
  auto strings = walk::parallel::methods<StringSet, MergeContainers<StringSet>>(
      scope, [&](DexMethod* m) { return StringSet{show(m)}; }, num_threads);
  EXPECT_THAT(strings,
              ::testing::UnorderedElementsAre("LFoo;.bar:()V", "LFoo;.baz:()V",
                                              "LFoo;.qux:()V",
                                              "LFoo;.quux:()V"));
}

// A non-identity `init` must be folded in exactly once, whatever the thread
// count. Seeding the per-thread slots with `init` instead of the identity
// folds it once per thread plus once at the end, which makes the result vary
// with the host's core count.
TEST_F(WalkersTest, accumulate_with_init_is_thread_count_independent) {
  ClassCreator cc(DexType::make_type("LInit;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(DexMethod::make_method("LInit;.a:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  cc.add_method(DexMethod::make_method("LInit;.b:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  cc.add_method(DexMethod::make_method("LInit;.c:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));

  Scope scope{cc.create()};
  constexpr size_t kInit = 100;
  for (size_t num_threads : {size_t(1), size_t(2), size_t(8)}) {
    auto sum = walk::parallel::methods<size_t>(
        scope, [](DexMethod*) { return size_t(1); }, num_threads, kInit);
    EXPECT_EQ(sum, kInit + 3) << "methods, " << num_threads << " threads";

    // The `classes` overload seeds its slots the same way.
    auto class_sum = walk::parallel::classes<size_t>(
        scope, [](DexClass*) { return size_t(1); }, num_threads, kInit);
    EXPECT_EQ(class_sum, kInit + 1) << "classes, " << num_threads << " threads";

    // A non-arithmetic Accumulator with a non-trivial identity: the empty set.
    using StringSet = std::unordered_set<std::string>;
    StringSet seed{"seed"};
    auto merged =
        walk::parallel::methods<StringSet, MergeContainers<StringSet>>(
            scope, [](DexMethod* m) { return StringSet{show(m)}; }, num_threads,
            seed);
    EXPECT_EQ(merged.size(), 4u) << "merge, " << num_threads << " threads";
    EXPECT_EQ(merged.count("seed"), 1u);
  }
}

namespace {

std::unique_ptr<DexAnnotationSet> make_annotation_set(const char* marker) {
  auto annotation = std::make_unique<DexAnnotation>(
      DexType::make_type("LAnno;"), DAV_RUNTIME);
  annotation->add_element(
      "value",
      std::make_unique<DexEncodedValueString>(DexString::make_string(marker)));
  auto annotation_set = std::make_unique<DexAnnotationSet>();
  annotation_set->add_annotation(std::move(annotation));
  return annotation_set;
}

// Counts how many instances exist, including copies.
struct CountingReduce {
  inline static std::atomic<size_t> constructions{0};
  CountingReduce() { constructions.fetch_add(1); }
  CountingReduce(const CountingReduce& /* other */) {
    constructions.fetch_add(1);
  }
  void operator()(size_t addend, size_t* accumulator) const {
    *accumulator += addend;
  }
};

} // namespace

// The reducing `classes` and `fields` walks combine each item into a worker's
// accumulator and fold the accumulators with one and the same `Reduce`.
TEST_F(WalkersTest, classes_and_fields_use_one_reduce_instance) {
  ClassCreator cc(DexType::make_type("LReduceOnce;"));
  cc.set_super(type::java_lang_Object());
  cc.add_field(DexField::make_field("LReduceOnce;.f:I")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  cc.add_field(
      DexField::make_field("LReduceOnce;.g:I")->make_concrete(ACC_PUBLIC));
  Scope scope{cc.create()};

  CountingReduce::constructions.store(0);
  auto class_sum = walk::parallel::classes<size_t, CountingReduce>(
      scope, [](DexClass*) { return size_t(1); }, /* num_threads */ 4);
  EXPECT_EQ(class_sum, 1u);
  EXPECT_EQ(CountingReduce::constructions.load(), 1u);

  CountingReduce::constructions.store(0);
  auto field_sum = walk::parallel::fields<size_t, CountingReduce>(
      scope, [](DexField*) { return size_t(1); }, /* num_threads */ 4);
  EXPECT_EQ(field_sum, 2u);
  EXPECT_EQ(CountingReduce::constructions.load(), 1u);
}

// The reducing `methods` walks construct the `Reduce` they fold with only after
// the walk, so no walker sees it. The walk whose walker returns an
// `Accumulator` combines each result with an instance of its own, which exists
// while the walk runs.
TEST_F(WalkersTest, methods_construct_the_fold_reduce_after_the_walk) {
  ClassCreator cc(DexType::make_type("LReduceLate;"));
  cc.set_super(type::java_lang_Object());
  for (const char* m : {"a", "b"}) {
    cc.add_method(
        DexMethod::make_method(std::string("LReduceLate;.") + m + ":()V")
            ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  }
  Scope scope{cc.create()};

  CountingReduce::constructions.store(0);
  auto seen_by_updating = walk::parallel::methods<size_t, CountingReduce>(
      scope,
      [](DexMethod*, size_t* acc) {
        *acc += CountingReduce::constructions.load();
      },
      /* num_threads */ 4);
  EXPECT_EQ(seen_by_updating, 0u);
  EXPECT_EQ(CountingReduce::constructions.load(), 1u);

  CountingReduce::constructions.store(0);
  auto seen_by_returning = walk::parallel::methods<size_t, CountingReduce>(
      scope,
      [](DexMethod*) { return CountingReduce::constructions.load(); },
      /* num_threads */ 4);
  // Each of the two methods sees only the combining instance.
  EXPECT_EQ(seen_by_returning, 2u);
  EXPECT_EQ(CountingReduce::constructions.load(), 2u);
}

// Every static field value and every annotation of a class, its fields, its
// methods and their parameters is visited once.
TEST_F(WalkersTest, encoded_values) {
  ClassCreator cc(DexType::make_type("LValues;"));
  cc.set_super(type::java_lang_Object());
  cc.add_field(DexField::make_field("LValues;.with_value:Ljava/lang/String;")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
                                   std::make_unique<DexEncodedValueString>(
                                       DexString::make_string("static"))));
  cc.add_field(DexField::make_field("LValues;.zero_value:I")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  auto* field = DexField::make_field("LValues;.instance:I")
                    ->make_concrete(ACC_PUBLIC | ACC_SYNTHETIC);
  ASSERT_TRUE(field->attach_annotation_set(make_annotation_set("field")));
  cc.add_field(field);
  auto* method =
      DexMethod::make_method("LValues;.m:(I)V")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_SYNTHETIC, false);
  ASSERT_TRUE(method->attach_annotation_set(make_annotation_set("method")));
  method->attach_param_annotation_set(0, make_annotation_set("parameter"));
  cc.add_method(method);
  auto* cls = cc.create();
  ASSERT_TRUE(cls->attach_annotation_set(make_annotation_set("class")));

  std::mutex mutex;
  std::vector<std::string> strings;
  walk::parallel::encoded_values(Scope{cls}, [&](const Gatherable& value) {
    std::vector<const DexString*> value_strings;
    value.gather_strings(value_strings);
    std::lock_guard<std::mutex> lock(mutex);
    for (const auto* string : value_strings) {
      if (string->str() != "value") {
        strings.emplace_back(string->str());
      }
    }
  });
  EXPECT_THAT(strings,
              ::testing::UnorderedElementsAre("static", "field", "method",
                                              "parameter", "class"));
}

namespace {

// A class `name` with static methods `a`, `b` and `skip`, a virtual method
// `v`, and static and instance fields `s`, `i` and `skip_f`.
DexClass* make_members_class(const std::string& name) {
  ClassCreator cc(DexType::make_type(name));
  cc.set_super(type::java_lang_Object());
  for (const char* m : {"a", "b", "skip"}) {
    cc.add_method(DexMethod::make_method(name + "." + m + ":()V")
                      ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  }
  cc.add_method(DexMethod::make_method(name + ".v:()V")
                    ->make_concrete(ACC_PUBLIC, /* is_virtual */ true));
  cc.add_field(DexField::make_field(name + ".s:I")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  cc.add_field(DexField::make_field(name + ".i:I")->make_concrete(ACC_PUBLIC));
  cc.add_field(
      DexField::make_field(name + ".skip_f:I")->make_concrete(ACC_PUBLIC));
  return cc.create();
}

using Names = std::vector<std::string>;

// Appends the addend's names, so that a reduction keeps every visit.
struct AppendNames {
  void operator()(const Names& addend, Names* accumulator) const {
    accumulator->insert(accumulator->end(), addend.begin(), addend.end());
  }
};

Names sorted(Names names) {
  std::sort(names.begin(), names.end());
  return names;
}

// Both a walker taking an `Accumulator*` and one returning an `Accumulator`.
struct TwoWayWalker {
  template <class Member>
  void operator()(Member* member, Names* acc) const {
    acc->push_back(show(member));
  }
  template <class Member>
  Names operator()(Member* /* member */) const {
    return {"returned"};
  }
};

} // namespace

// Every form visits each member that the filter accepts exactly once, and
// without a filter every member; a reducing form folds in `init` once.
TEST_F(WalkersTest, individually_visits_each_accepted_member_once) {
  Scope scope{make_members_class("LInd1;"), make_members_class("LInd2;")};
  auto not_skip_m = [](DexMethod* m) { return m->str() != "skip"; };
  auto not_skip_f = [](DexField* f) { return f->str() != "skip_f"; };
  const Names accepted_methods =
      sorted({"LInd1;.a:()V", "LInd1;.b:()V", "LInd1;.v:()V", "LInd2;.a:()V",
              "LInd2;.b:()V", "LInd2;.v:()V"});
  Names all_methods = accepted_methods;
  all_methods.emplace_back("LInd1;.skip:()V");
  all_methods.emplace_back("LInd2;.skip:()V");
  all_methods = sorted(all_methods);
  const Names accepted_fields =
      sorted({"LInd1;.s:I", "LInd1;.i:I", "LInd2;.s:I", "LInd2;.i:I"});
  Names all_fields = accepted_fields;
  all_fields.emplace_back("LInd1;.skip_f:I");
  all_fields.emplace_back("LInd2;.skip_f:I");
  all_fields = sorted(all_fields);
  auto with_init = [](Names names) {
    names.emplace_back("init");
    return sorted(std::move(names));
  };
  auto add_name = [](auto* member, Names* acc) {
    acc->push_back(show(member));
  };
  auto return_name = [](auto* member) { return Names{show(member)}; };

  for (size_t num_threads : {size_t(1), size_t(2), size_t(8)}) {
    SCOPED_TRACE(std::to_string(num_threads) + " threads");
    std::mutex mutex;
    Names visited;
    auto record = [&](auto* member) {
      auto name = show(member);
      std::lock_guard<std::mutex> lock(mutex);
      visited.push_back(std::move(name));
    };

    walk::parallel::methods_individually(scope, not_skip_m, record,
                                         num_threads);
    Names seen_0 = std::exchange(visited, {});
    EXPECT_EQ(sorted(std::move(seen_0)), accepted_methods);
    walk::parallel::methods_individually(scope, record, num_threads);
    Names seen_1 = std::exchange(visited, {});
    EXPECT_EQ(sorted(std::move(seen_1)), all_methods);
    walk::parallel::fields_individually(scope, not_skip_f, record, num_threads);
    Names seen_2 = std::exchange(visited, {});
    EXPECT_EQ(sorted(std::move(seen_2)), accepted_fields);
    walk::parallel::fields_individually(scope, record, num_threads);
    Names seen_3 = std::exchange(visited, {});
    EXPECT_EQ(sorted(std::move(seen_3)), all_fields);

    const Names init{"init"};
    EXPECT_EQ(sorted(walk::parallel::methods_individually<Names, AppendNames>(
                  scope, not_skip_m, add_name, num_threads, init)),
              with_init(accepted_methods));
    EXPECT_EQ(sorted(walk::parallel::methods_individually<Names, AppendNames>(
                  scope, not_skip_m, return_name, num_threads, init)),
              with_init(accepted_methods));
    EXPECT_EQ(sorted(walk::parallel::methods_individually<Names, AppendNames>(
                  scope, add_name, num_threads, init)),
              with_init(all_methods));
    EXPECT_EQ(sorted(walk::parallel::methods_individually<Names, AppendNames>(
                  scope, return_name, num_threads)),
              all_methods);
    EXPECT_EQ(sorted(walk::parallel::fields_individually<Names, AppendNames>(
                  scope, not_skip_f, add_name, num_threads, init)),
              with_init(accepted_fields));
    EXPECT_EQ(sorted(walk::parallel::fields_individually<Names, AppendNames>(
                  scope, not_skip_f, return_name, num_threads, init)),
              with_init(accepted_fields));
    EXPECT_EQ(sorted(walk::parallel::fields_individually<Names, AppendNames>(
                  scope, add_name, num_threads, init)),
              with_init(all_fields));
    EXPECT_EQ(sorted(walk::parallel::fields_individually<Names, AppendNames>(
                  scope, return_name, num_threads)),
              all_fields);

    // A walker that can be called both ways updates the accumulator.
    EXPECT_EQ(sorted(walk::parallel::methods_individually<Names, AppendNames>(
                  scope, not_skip_m, TwoWayWalker(), num_threads)),
              accepted_methods);
    EXPECT_EQ(sorted(walk::parallel::fields_individually<Names, AppendNames>(
                  scope, TwoWayWalker(), num_threads)),
              all_fields);
  }

  // The walks take the same class containers as `methods` and `fields`.
  UnorderedSet<DexClass*> class_set;
  for (auto* cls : scope) {
    class_set.insert(cls);
  }
  auto from_set = walk::parallel::methods_individually<Names, AppendNames>(
      class_set, return_name, /* num_threads */ 2);
  EXPECT_EQ(sorted(std::move(from_set)), all_methods);
}

// The reducing `*_individually` walks whose walker returns a value construct
// one `Reduce` before the work, which combines each result and then folds;
// those whose walker updates an accumulator construct one only after the work,
// so no walker sees it.
TEST_F(WalkersTest, individually_constructs_one_reduce) {
  Scope scope{make_members_class("LIndReduce;")};
  auto returning = [](auto* /* member */) {
    return CountingReduce::constructions.load();
  };
  auto updating = [](auto* /* member */, size_t* acc) {
    *acc += CountingReduce::constructions.load();
  };

  CountingReduce::constructions.store(0);
  auto methods_returning =
      walk::parallel::methods_individually<size_t, CountingReduce>(
          scope, returning, /* num_threads */ 4);
  // Each of the four methods sees the one instance.
  EXPECT_EQ(methods_returning, 4u);
  EXPECT_EQ(CountingReduce::constructions.load(), 1u);

  CountingReduce::constructions.store(0);
  auto methods_updating =
      walk::parallel::methods_individually<size_t, CountingReduce>(
          scope, updating, /* num_threads */ 4);
  EXPECT_EQ(methods_updating, 0u);
  EXPECT_EQ(CountingReduce::constructions.load(), 1u);

  CountingReduce::constructions.store(0);
  auto fields_returning =
      walk::parallel::fields_individually<size_t, CountingReduce>(
          scope, returning, /* num_threads */ 4);
  // Each of the three fields sees the one instance.
  EXPECT_EQ(fields_returning, 3u);
  EXPECT_EQ(CountingReduce::constructions.load(), 1u);

  CountingReduce::constructions.store(0);
  auto fields_updating =
      walk::parallel::fields_individually<size_t, CountingReduce>(
          scope, updating, /* num_threads */ 4);
  EXPECT_EQ(fields_updating, 0u);
  EXPECT_EQ(CountingReduce::constructions.load(), 1u);
}

// Unlike `methods`, two methods of one class can be processed at the same
// time: each walker waits until both have started. Processing one class's
// methods one after another would wait out the deadline instead.
TEST_F(WalkersTest, methods_individually_runs_one_classes_methods_together) {
  ClassCreator cc(DexType::make_type("LTogether;"));
  cc.set_super(type::java_lang_Object());
  for (const char* m : {"a", "b"}) {
    cc.add_method(
        DexMethod::make_method(std::string("LTogether;.") + m + ":()V")
            ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  }
  Scope scope{cc.create()};
  std::atomic<size_t> started{0};
  auto together = walk::parallel::methods_individually<size_t>(
      scope,
      [&](DexMethod*) -> size_t {
        started++;
        auto deadline =
            std::chrono::steady_clock::now() + std::chrono::seconds(60);
        while (started < 2 && std::chrono::steady_clock::now() < deadline) {
          std::this_thread::yield();
        }
        return started >= 2 ? 1 : 0;
      },
      /* num_threads */ 2);
  EXPECT_EQ(together, 2u);
}

// `code_individually` visits each method that has code and that the filter
// accepts, once, with that method's code.
TEST_F(WalkersTest, code_individually_visits_each_accepted_code_once) {
  ClassCreator cc(DexType::make_type("LCode;"));
  cc.set_super(type::java_lang_Object());
  for (const char* m : {"a", "b", "skip"}) {
    cc.add_method(
        DexMethod::make_method(std::string("LCode;.") + m + ":()V")
            ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                            assembler::ircode_from_string("((return-void))"),
                            /* is_virtual */ false));
  }
  cc.add_method(DexMethod::make_method("LCode;.no_code:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  Scope scope{cc.create()};
  auto not_skip = [](DexMethod* m) { return m->str() != "skip"; };
  for (size_t num_threads : {size_t(1), size_t(2), size_t(8)}) {
    std::mutex mutex;
    std::vector<std::string> visited;
    walk::parallel::code_individually(
        scope, not_skip,
        [&](DexMethod* m, IRCode& code) {
          EXPECT_EQ(&code, m->get_code());
          std::lock_guard<std::mutex> lock(mutex);
          visited.push_back(show(m));
        },
        num_threads);
    EXPECT_THAT(visited,
                ::testing::UnorderedElementsAre("LCode;.a:()V", "LCode;.b:()V"))
        << num_threads << " threads";

    std::atomic<size_t> all_visits{0};
    walk::parallel::code_individually(
        scope, [&](DexMethod*, IRCode&) { all_visits++; }, num_threads);
    EXPECT_EQ(all_visits, 3u) << num_threads << " threads";
  }
}
