/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

/**
 * Randomized malloc, for detecting memory-based non-determinisms in redex.
 * To use, build redex-all-malloc-dbg, and then run as follows (you'll probably
 * want all the args from a "real" redex run, but this is the idea):
 *
 *   MALLOC_SEED=seed1 ./redex-all-malloc-dbg --out out-seed1.apk in.apk
 *   MALLOC_SEED=seed2 ./redex-all-malloc-dbg --out out-seed2.apk in.apk
 *
 * If the two output APKs differ, it could be because of an indeterminism
 * caused by branching on pointer values (e.g. containers sorted by pointer
 * keys).
 *
 * Note that this is NOT an attempt to make a deterministic allocator. System
 * malloc is non deterministic (practically speaking), but it will often behave
 * very similarly, which can hide non determinisms caused by pointers. This
 * allocator is intended to make such non determinisms happen *every* time,
 * instead of only once in a while.
 *
 * redex-all-malloc-dbg is also the only binary built with
 * REDEX_PERTURB_UNORDERED=1 (see build_defs.bzl), which scrambles Unordered*
 * iteration order per container per run. So a difference between two runs can
 * equally well be an iteration-order dependence rather than a pointer-value
 * one. REDEX_PERTURB_SEED varies (or, best-effort, pins) that second source the
 * way MALLOC_SEED does the first; to tell the two apart, hold one seed fixed
 * while varying the other.
 */

#ifdef __APPLE__
#include <dlfcn.h>
#endif

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#include <map>
#include <vector>

#include "Debug.h"

namespace {

// splitmix64, seeded with the FNV-1a hash of a string.
class Prng {
 public:
  explicit Prng(const char* seed) { reseed(seed); }

  uint64_t next() {
    uint64_t z = (m_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
  }

  void reseed(const char* seed) {
    m_state = 0xcbf29ce484222325ULL;
    for (const char* c = seed; *c != '\0'; ++c) {
      m_state ^= static_cast<unsigned char>(*c);
      m_state *= 0x100000001b3ULL;
    }
  }

 private:
  uint64_t m_state{0};
};

// Fills [ptr, ptr + size) with a Weyl sequence starting at `start`: every
// 8-byte word differs from its neighbors and depends on the seed, at the cost
// of one add and one store per word. The word stores need `ptr` to be 8-byte
// aligned whenever `size` is at least 8: every block comes from the system
// allocator, which aligns blocks to 16 bytes on 64-bit Linux and macOS
// whatever their size.
void fill_garbage(void* ptr, size_t size, uint64_t start) {
  constexpr uint64_t kStep = 0x9e3779b97f4a7c15ULL;
  auto* words = static_cast<uint64_t*>(ptr);
  const size_t num_words = size / sizeof(uint64_t);
  uint64_t value = start;
  for (size_t i = 0; i < num_words; ++i) {
    words[i] = value;
    value += kStep;
  }
  auto* tail = reinterpret_cast<unsigned char*>(words + num_words);
  for (size_t i = 0; i < size % sizeof(uint64_t); ++i) {
    tail[i] = static_cast<unsigned char>(value >> (8 * i));
  }
}

} // namespace

#ifdef __APPLE__
typedef void* (*MallocFn)(size_t);
static auto libc_malloc =
    reinterpret_cast<MallocFn>(dlsym(RTLD_NEXT, "malloc"));
typedef void* (*CallocFn)(size_t, size_t);
static auto libc_calloc =
    reinterpret_cast<CallocFn>(dlsym(RTLD_NEXT, "calloc"));
typedef void* (*MemalignFn)(size_t, size_t);
static auto libc_memalign =
    reinterpret_cast<MemalignFn>(dlsym(RTLD_NEXT, "memalign"));
typedef int (*PosixMemalignFn)(void**, size_t, size_t);
static auto libc_posix_memalign =
    reinterpret_cast<MemalignFn>(dlsym(RTLD_NEXT, "posix_memalign"));
#endif

#ifdef __linux__
extern "C" {
extern void* __libc_malloc(size_t size); // NOLINT(bugprone-reserved-identifier)
// NOLINTNEXTLINE(bugprone-reserved-identifier)
extern void* __libc_calloc(size_t nelem, size_t elsize);
// NOLINTNEXTLINE(bugprone-reserved-identifier)
extern void* __libc_memalign(size_t alignment, size_t size);
// This isn't found?
// extern int __posix_memalign(void** out, size_t alignment, size_t size);
}

static auto libc_malloc = __libc_malloc; // NOLINT(bugprone-reserved-identifier)
static auto libc_calloc = __libc_calloc; // NOLINT(bugprone-reserved-identifier)
// NOLINTNEXTLINE(bugprone-reserved-identifier)
static auto libc_memalign = __libc_memalign;
// static auto libc_posix_memalign = __posix_memalign;
#endif

namespace {

size_t next_power_of_two(size_t x) {
  // Turn off all but msb.
  while ((x & (x - 1)) != 0) {
    x &= x - 1;
  }
  return x << 1;
}

constexpr bool PRINT_SEED = false;

template <bool ENABLE_RAND>
class MallocDebug {
 public:
  explicit MallocDebug() : m_rand("wharblegarbl") {
    const char* seed_env = getenv("MALLOC_SEED");
    if (seed_env != nullptr) {
      if (PRINT_SEED) {
        printf("re-seeding with %s\n", seed_env);
      }
      m_rand.reseed(seed_env);
    }
  }

  void* malloc(size_t size, bool randomize = true) noexcept {
    if (m_in_malloc) {
      return libc_malloc(size);
    }
    m_in_malloc = true;
    auto ret = malloc_impl<false>(
        randomize, size, m_blocks, [](size_t s) { return libc_malloc(s); });
    m_in_malloc = false;
    return ret;
  }

  void* calloc(size_t nelem, size_t elsize) noexcept {
    if (m_in_malloc) {
      return libc_calloc(nelem, elsize);
    }
    m_in_malloc = true;
    auto ret = malloc_impl<true>(false, nelem * elsize, m_blocks, [](size_t s) {
      return libc_malloc(s);
    });
    m_in_malloc = false;
    return ret;
  }

  void* memalign(size_t alignment,
                 size_t bytes,
                 bool randomize = true) noexcept {
    if (m_in_malloc) {
      return libc_memalign(alignment, bytes);
    }
    m_in_malloc = true;
    auto ret = malloc_impl<false>(
        randomize,
        bytes,
        m_aligned_blocks[alignment],
        [](size_t, size_t a, size_t b) { return libc_memalign(a, b); },
        alignment,
        bytes);
    m_in_malloc = false;
    return ret;
  }

  int posix_memalign(void** out,
                     size_t alignment,
                     size_t size,
                     bool randomize = true) noexcept {
    if (m_in_malloc) {
      *out = memalign(alignment, size);
      return 0;
    }
    m_in_malloc = true;
    auto ret = malloc_impl<false>(
        randomize,
        size,
        m_aligned_blocks[alignment],
        [](size_t, size_t a, size_t b) { return libc_memalign(a, b); },
        alignment,
        size);
    m_in_malloc = false;
    *out = ret;
    return 0;
  }

 private:
  struct Block {
    void* ptr;
    size_t size;
    Block(void* ptr, size_t size) : ptr(ptr), size(size) {}
    ~Block() { free(ptr); }

    Block(const Block&) = delete;
    Block(Block&& other) noexcept : ptr(other.release()), size(other.size) {}

    Block& operator=(const Block&) = delete;
    Block& operator=(Block&& rhs) noexcept {
      ptr = rhs.release();
      size = rhs.size;
      return *this;
    }

    void* release() {
      void* tmp = ptr;
      ptr = nullptr;
      return tmp;
    }
  };

  bool m_in_malloc = false;
  using BlockCache = std::map<size_t, std::vector<Block>>;
  BlockCache m_blocks;
  std::map<size_t, BlockCache> m_aligned_blocks;
  Prng m_rand;

  template <bool ZERO, typename Fn, typename... Args>
  void* malloc_impl(bool randomize,
                    size_t size,
                    BlockCache& blocks,
                    Fn fn,
                    Args... args) noexcept {
    size_t block_count = 8;

    // Size scheme (this rounds block sizes; the system allocator picks the
    // addresses):
    //   up to 1024, round up to a multiple of 4: this range has the highest
    //   padding overhead
    //   up to 64k, round up to a multiple of 1024: that may amortize
    //   powers of 2 from here: not enough overlapping entries

    auto round_up = [](size_t n, size_t r) { return (n + r - 1) & ~(r - 1); };

    auto next_size = size <= 1024 ? round_up(size, 4)
                     : size <= static_cast<size_t>(64 * 1024)
                         ? round_up(size, 1024)
                         : next_power_of_two(size);

    // For sizes >= 1M, reduce the block count.
    if (next_size >= 1024 * 1024) {
      block_count = 4;
    }

    auto it = blocks.find(next_size);
    if (it == blocks.end()) {
      it = blocks.emplace(next_size, std::vector<Block>()).first;
    }

    auto& vec = it->second;

    while (vec.size() < block_count) {
      auto ptr = fn(next_size, args...);
      vec.emplace_back(ptr, next_size);
    }

    auto idx = m_rand.next() % block_count;
    auto block_size = vec[idx].size;
    void* block_ptr = vec[idx].release();
    vec.erase(vec.begin() + idx);

    always_assert(block_size >= size);

    if (ZERO) {
      // Zero out.
      memset(block_ptr, 0, size);
    } else if (ENABLE_RAND && randomize) {
      fill_garbage(block_ptr, size, m_rand.next());
    }

    return block_ptr;
  }
};

thread_local MallocDebug<true> malloc_debug;
bool shutdown{false};

} // namespace

extern "C" {

void* malloc(size_t size) {
  if (shutdown) {
    return libc_malloc(size);
  }
  return malloc_debug.malloc(size);
}

void* calloc(size_t nmemb, size_t size) {
  if (shutdown) {
    return libc_calloc(nmemb, size);
  }
  return malloc_debug.calloc(nmemb, size);
}

void* memalign(size_t alignment, size_t bytes) {
  if (shutdown) {
    return libc_memalign(alignment, bytes);
  }
  return malloc_debug.memalign(alignment, bytes);
}

int posix_memalign(void** memptr, size_t alignment, size_t size) {
  if (shutdown) {
    *memptr = memalign(alignment, size);
    return 0;
  }
  return malloc_debug.posix_memalign(memptr, alignment, size);
}
} // extern "C"

namespace malloc_debug {

void set_shutdown() { shutdown = true; }

} // namespace malloc_debug
