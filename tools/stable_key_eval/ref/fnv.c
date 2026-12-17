/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <stddef.h>
#include <stdint.h>
uint64_t fnv1a64(const unsigned char* p, size_t n) {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0; i < n; i++) {
    h ^= p[i];
    h *= 1099511628211ULL;
  }
  return h;
}
uint32_t fnv1a32(const unsigned char* p, size_t n) {
  uint32_t h = 2166136261U;
  for (size_t i = 0; i < n; i++) {
    h ^= p[i];
    h *= 16777619U;
  }
  return h;
}
static inline uint64_t mix64(uint64_t z) {
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
/* hs: n token hashes; out: k slot minima (full 64-bit). */
void minhash(const uint64_t* hs, size_t n, uint64_t* out, size_t k) {
  for (size_t j = 0; j < k; j++) {
    uint64_t m = UINT64_MAX;
    uint64_t salt = (uint64_t)(j + 1) * 0x9E3779B97F4A7C15ULL;
    for (size_t i = 0; i < n; i++) {
      uint64_t v = mix64(hs[i] ^ salt);
      if (v < m) m = v;
    }
    out[j] = m;
  }
}
