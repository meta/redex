/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <optional>

#include "ControlFlow.h"
#include "Creators.h"
#include "Debug.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "ResultPropagation.h"
#include "Show.h"

const DexMethodRef* get_invoked_method(cfg::ControlFlowGraph* cfg) {
  auto iterable = cfg::InstructionIterable(*cfg);
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    if (opcode::is_a_method_invoke(it->insn->opcode())) {
      return it->insn->get_method();
    }
  }
  always_assert_log(false, "can't find invoke in %s", SHOW(*cfg));
}

void test_get_return_param_index(const std::string& code_str,
                                 std::optional<ParamIndex> expected) {
  auto code = assembler::ircode_from_string(code_str);
  code->build_cfg();
  auto& cfg = code->cfg();

  method_override_graph::Graph graph;
  ReturnParamResolver resolver(graph);
  UnorderedMap<const DexMethod*, ParamIndex> methods_which_return_parameter;
  auto const actual =
      resolver.get_return_param_index(cfg, methods_which_return_parameter);

  EXPECT_EQ(expected, actual);
};

class ResultPropagationTest : public RedexTest {};

TEST_F(ResultPropagationTest, trivial) {
  const auto& code_str = R"(
    (
      (return-void)
    )
  )";
  test_get_return_param_index(code_str, std::nullopt);
}

TEST_F(ResultPropagationTest, return_non_param) {
  const auto& code_str = R"(
    (
      (const v0 1)
      (return v0)
    )
  )";
  test_get_return_param_index(code_str, std::nullopt);
}

TEST_F(ResultPropagationTest, return_first_param) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (return v0)
    )
  )";
  test_get_return_param_index(code_str, 0);
}

TEST_F(ResultPropagationTest, return_second_param) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (return v1)
    )
  )";
  test_get_return_param_index(code_str, 1);
}

TEST_F(ResultPropagationTest, return_first_param_after_move) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (move v1 v0)
      (return v1)
    )
  )";
  test_get_return_param_index(code_str, 0);
}

TEST_F(ResultPropagationTest, return_second_param_wide) {
  const auto& code_str = R"(
    (
      (load-param-wide v0)
      (load-param-wide v1)
      (return-wide v1)
    )
  )";
  test_get_return_param_index(code_str, 1);
}

TEST_F(ResultPropagationTest, return_second_param_wide_after_move) {
  const auto& code_str = R"(
    (
      (load-param-wide v0)
      (load-param-wide v1)
      (move-wide v2 v1)
      (return-wide v2)
    )
  )";
  test_get_return_param_index(code_str, 1);
}

TEST_F(ResultPropagationTest, return_second_param_wide_clobbered) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (load-param-wide v1)
      (move v2 v0)
      (return-wide v1)
    )
  )";
  test_get_return_param_index(code_str, std::nullopt);
}

TEST_F(ResultPropagationTest, return_check_cast) {
  const auto& code_str = R"(
    (
      (load-param-object v0)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (return-object v1)
    )
  )";
  test_get_return_param_index(code_str, 0);
}

TEST_F(ResultPropagationTest, return_unknown_invoke) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (invoke-static (v0) "LCls;.foo:(I)V")
      (move-result v1)
      (return v1)
    )
  )";
  test_get_return_param_index(code_str, std::nullopt);
}

TEST_F(ResultPropagationTest, return_unknown_irrelevant_invoke) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (const v0 1)
      (invoke-static (v0) "LCls;.foo:(I)V")
      (move-result v1)
      (return v1)
    )
  )";
  test_get_return_param_index(code_str, std::nullopt);
}

TEST_F(ResultPropagationTest, return_receiver_of_framework_method) {
  const auto& code_str = R"(
    (
      (load-param-object v0)
      (const v1 "foo")
      (invoke-virtual (v0 v1) "Ljava/lang/StringBuilder;.append:(Ljava/lang/String;)Ljava/lang/StringBuilder;")
      (move-result v2)
      (return v2)
    )
  )";
  test_get_return_param_index(code_str, 0);
}

TEST_F(ResultPropagationTest, return_receiver_of_framework_bridge_method) {
  const auto& code_str = R"(
    (
      (load-param-object v0)
      (const v1 "foo")
      (invoke-virtual (v0 v1) "Ljava/lang/StringBuilder;.append:(Ljava/lang/String;)Ljava/lang/Appendable;")
      (move-result v2)
      (return v2)
    )
  )";
  test_get_return_param_index(code_str, 0);
}

namespace {

// C and D implement interface I; their only common superclass is Object.
// Interface J extends interfaces X and Y; class A implements X, and class B
// extends A and implements Y. Class Q extends P, and neither has interfaces.
// Returns the move-results left in `body` after ResultPropagation, where
// LK;.idI, LK;.idC, LK;.idA and LK;.idP return their parameter.
std::vector<IRInstruction*> remaining_move_results(
    const std::string& body,
    const std::function<void(cfg::ControlFlowGraph&)>& edit = nullptr) {
  auto* i_type = DexType::make_type("LI;");
  ClassCreator i_creator(i_type);
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.create();
  for (const auto* name : {"LC;", "LD;"}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_interface(i_type);
    creator.create();
  }
  auto make_interface = [](const char* name,
                           const std::vector<DexType*>& supers) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    for (auto* super : supers) {
      creator.add_interface(super);
    }
    return creator.create()->get_type();
  };
  auto make_class = [](const char* name, DexType* super, DexType* interface) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(super);
    if (interface != nullptr) {
      creator.add_interface(interface);
    }
    return creator.create()->get_type();
  };
  auto* x = make_interface("LX;", {});
  auto* y = make_interface("LY;", {});
  make_interface("LJ;", {x, y});
  make_class("LB;", make_class("LA;", type::java_lang_Object(), x), y);
  make_class("LQ;", make_class("LP;", type::java_lang_Object(), nullptr),
             nullptr);
  auto make_id = [](const std::string& type) {
    return assembler::method_from_string(
        "(method (public static) \"LK;.id" + type.substr(2, 1) + ":(" + type +
        ")" + type + "\" ((load-param-object v0) (return-object v0)))");
  };
  auto* id = make_id("[LI;");
  auto* id_c = make_id("[LC;");
  auto* id_a = make_id("[LA;");
  auto* id_p = make_id("[LP;");
  auto code = assembler::ircode_from_string(body);
  code->build_cfg();
  if (edit) {
    edit(code->cfg());
  }
  method_override_graph::Graph graph;
  ReturnParamResolver resolver(graph);
  UnorderedMap<const DexMethod*, ParamIndex> methods_which_return_parameter{
      {id, 0}, {id_c, 0}, {id_a, 0}, {id_p, 0}};
  UnorderedSet<DexMethod*> callee_blocklist;
  ResultPropagation rp(methods_which_return_parameter, resolver,
                       callee_blocklist);
  PassManager mgr({});
  rp.patch(mgr, code->cfg());
  std::vector<IRInstruction*> move_results;
  for (const auto& mie : cfg::InstructionIterable(code->cfg())) {
    if (opcode::is_a_move_result(mie.insn->opcode())) {
      move_results.push_back(mie.insn);
    }
  }
  return move_results;
}

} // namespace

/*
 * static I[] idI(I[] a) { return a; }
 * static void call(boolean f, C[] cs, D[] ds) {
 *   sink(f ? idI(cs) : idI(ds));
 * }
 *
 * Forwarding the arguments would give ART's verifier C[] and D[] to merge,
 * which it merges to Object[] and does not accept as an I[].
 */
TEST_F(ResultPropagationTest, results_merged_with_other_values_stay) {
  auto move_results = remaining_move_results(R"(
    (
      (load-param v5)
      (load-param-object v6)
      (load-param-object v7)
      (if-eqz v5 :other)
      (invoke-static (v6) "LK;.idI:([LI;)[LI;")
      (move-result-object v0)
      (goto :join)
      (:other)
      (invoke-static (v7) "LK;.idI:([LI;)[LI;")
      (move-result-object v0)
      (:join)
      (invoke-static (v0) "LK;.sink:([LI;)V")
      (return-void)
    )
  )");
  EXPECT_EQ(move_results.size(), 2u);
}

// Without a merge, the argument is forwarded.
TEST_F(ResultPropagationTest, result_not_merged_is_forwarded) {
  auto move_results = remaining_move_results(R"(
    (
      (load-param-object v6)
      (invoke-static (v6) "LK;.idI:([LI;)[LI;")
      (move-result-object v0)
      (invoke-static (v0) "LK;.sink:([LI;)V")
      (return-void)
    )
  )");
  EXPECT_TRUE(move_results.empty());
}

// A handler can stay after its throwing instructions are gone; the analysis
// of merges skips it.
TEST_F(ResultPropagationTest, result_merged_in_method_with_dead_handler_stays) {
  auto move_results = remaining_move_results(
      R"(
    (
      (load-param v5)
      (load-param-object v6)
      (load-param-object v7)
      (.try_start a)
      (invoke-static () "LK;.empty:()V")
      (.try_end a)
      (move-object v0 v7)
      (if-eqz v5 :join)
      (invoke-static (v6) "LK;.idI:([LI;)[LI;")
      (move-result-object v0)
      (:join)
      (invoke-static (v0) "LK;.sink:([LI;)V")
      (return-void)
      (.catch (a))
      (move-exception v4)
      (invoke-static (v4 v0) "LK;.consume:(Ljava/lang/Throwable;[LI;)V")
      (return-void)
    )
  )",
      [](cfg::ControlFlowGraph& cfg) {
        for (const auto& mie : cfg::InstructionIterable(cfg)) {
          if (mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
              mie.insn->get_method()->get_name()->str() == "empty") {
            cfg.remove_insn(cfg.find_insn(mie.insn));
            return;
          }
        }
      });
  EXPECT_EQ(move_results.size(), 1u);
}

/*
 * static A[] idA(A[] a) { return a; }
 * static void call(boolean f, B[] bs, J[] js) {
 *   X[] x = f ? idA(bs) : js;
 *   sinkX(x);
 * }
 *
 * A implements X, so A[] and J[] merge to an array of X. Forwarding `bs`
 * would merge B[] with J[] instead, and B implements Y too: a verifier that
 * merges a class and an interface to an interface of the class may pick
 * Y[], which `sinkX` does not accept. The result stays.
 */
TEST_F(ResultPropagationTest, result_of_array_of_class_with_interface_stays) {
  auto move_results = remaining_move_results(R"(
    (
      (load-param v5)
      (load-param-object v6)
      (load-param-object v7)
      (move-object v0 v7)
      (if-eqz v5 :join)
      (invoke-static (v6) "LK;.idA:([LA;)[LA;")
      (move-result-object v0)
      (:join)
      (invoke-static (v0) "LK;.sinkX:([LX;)V")
      (return-void)
    )
  )");
  EXPECT_EQ(move_results.size(), 1u);
}

// An identity on P[] is forwarded even where its result merges: P and Q have
// no interfaces, so a Q[] merges to an array of a class as a P[] does.
TEST_F(ResultPropagationTest,
       result_of_array_of_class_without_interface_is_forwarded) {
  auto move_results = remaining_move_results(R"(
    (
      (load-param v5)
      (load-param-object v6)
      (load-param-object v7)
      (move-object v0 v7)
      (if-eqz v5 :join)
      (invoke-static (v6) "LK;.idP:([LP;)[LP;")
      (move-result-object v0)
      (:join)
      (invoke-static (v0) "LK;.sinkP:([LP;)V")
      (return-void)
    )
  )");
  EXPECT_TRUE(move_results.empty());
}
