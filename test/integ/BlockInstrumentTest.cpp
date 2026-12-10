/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <json/json.h>

#include "Instrument.h"
#include "ProguardMap.h"
#include "RedexTest.h"

namespace {

Json::Value make_config(bool instrument_blocks_without_source_block) {
  Json::Value cfg;
  cfg["instrument_pass_enabled"] = true;
  auto& pass = cfg["InstrumentPass"];
  pass["instrumentation_strategy"] = "basic_block_tracing";
  pass["analysis_class_name"] =
      "Lcom/facebook/redextest/BlockInstrumentAnalysis;";
  for (const auto* name :
       {"onMethodBegin", "onMethodExit", "onMethodExitUnchecked", "onBlockHit",
        "onNonLoopBlockHit"}) {
    pass["analysis_method_names"].append(name);
  }
  pass["allowlist"].append(
      "Lcom/facebook/redextest/BlockInstrumentTarget;.catchFallsThrough:([I)I");
  pass["num_stats_per_method"] = 0;
  pass["max_num_blocks"] = 100;
  pass["instrument_catches"] = true;
  pass["instrument_blocks_without_source_block"] =
      instrument_blocks_without_source_block;
  return cfg;
}

} // namespace

class BlockInstrumentTest : public RedexIntegrationTest {
 protected:
  BlockInstrumentTest() {
    // As redex-all does without a ProGuard map: the pass writes the
    // deobfuscated names of the methods it instruments to its metadata.
    apply_deobfuscated_names(stores.at(0).get_dexen(), ProguardMap());
  }
};

// Without source blocks, every block of `catchFallsThrough` that has a
// successor is rejected as `NoSourceBlock`, and its handler also as a catch
// block. The pass must still count that handler as one rejected block.
TEST_F(BlockInstrumentTest, catchBlockWithoutSourceBlockIsRejectedOnce) {
  run_passes({new instrument::InstrumentPass}, nullptr,
             make_config(/* instrument_blocks_without_source_block */ false));

  const auto& metrics = pass_manager->get_pass_info()[0].metrics;
  auto metric = [&](const std::string& key) {
    auto it = metrics.find("block_instr.non_entry_blocks_stats." + key);
    EXPECT_NE(it, metrics.end()) << key;
    return it == metrics.end() ? -1 : it->second;
  };
  EXPECT_EQ(metric("skipped.catch_blocks"), 1);
  EXPECT_EQ(metric("skipped.no_source_blocks"), 3);
}
