/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Tests util/MallocDebug.cpp, the randomized allocator of redex-all-malloc-dbg,
// linked into this binary the way that binary links it (malloc_debug_library).
// Builds that cannot link it (no jemalloc: under sanitizers, on macOS) do not
// define MALLOC_DEBUG_LINKED and compile only a skipped placeholder, since the
// tests use glibc's allocation API (malloc_usable_size, memalign).

#include <gtest/gtest.h>

#if defined(MALLOC_DEBUG_LINKED)

#include <dlfcn.h>
#include <malloc.h>

#include <algorithm>
#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <new>
#include <numeric>
#include <optional>
#include <string>
#include <thread>
#include <vector>

#if defined(MALLOC_DEBUG_JEMALLOC)
#include <jemalloc/jemalloc.h>

extern "C" void* malloc_debug_new(size_t size);
#endif

namespace {

// Keeps the compiler from assuming anything about `value` or, for a pointer,
// the memory it points to. Without it, the compiler may fold loads of fresh,
// uninitialized memory, drop an allocation together with its free, or reject a
// constant it sees is invalid.
template <typename T>
T opaque(T value) {
  asm volatile("" : "+r"(value) : : "memory");
  return value;
}

bool is_aligned(const void* p, size_t alignment) {
  return reinterpret_cast<uintptr_t>(p) % alignment == 0;
}

size_t round_up(size_t size, size_t alignment) {
  return (size + alignment - 1) / alignment * alignment;
}

// Sizes from 0 to 70,000 bytes, in ascending order: all of them up to 4 KiB,
// where the size classes are narrow, then every 61st.
std::vector<size_t> test_sizes() {
  std::vector<size_t> sizes;
  for (size_t size = 0; size <= 70000; size += size < 4096 ? 1 : 61) {
    sizes.push_back(size);
  }
  return sizes;
}

// Sets an environment variable for the lifetime of the object.
class ScopedEnv {
 public:
  ScopedEnv(const char* name, const char* value) : m_name(name) {
    if (const char* old = getenv(name); old != nullptr) {
      m_old = old;
    }
    setenv(name, value, /* overwrite */ 1);
  }

  ScopedEnv(const ScopedEnv&) = delete;
  ScopedEnv& operator=(const ScopedEnv&) = delete;

  ~ScopedEnv() {
    if (m_old) {
      setenv(m_name, m_old->c_str(), /* overwrite */ 1);
    } else {
      unsetenv(m_name);
    }
  }

 private:
  const char* m_name;
  std::optional<std::string> m_old;
};

// Runs `fn` on a new thread. Each thread's allocator seeds itself from
// MALLOC_SEED on the thread's first allocation.
template <typename Fn>
auto run_on_new_thread_with_seed(const char* seed, Fn fn) {
  ScopedEnv env("MALLOC_SEED", seed);
  decltype(fn()) result{};
  std::thread([&]() { result = fn(); }).join();
  return result;
}

// A hash of the uninitialized contents of 64 blocks from malloc and 64 from
// operator new.
uint64_t hash_fresh_contents() {
  constexpr size_t kSize = 48;
  uint64_t hash = 0xcbf29ce484222325ULL;
  auto mix = [&](const unsigned char* bytes) {
    for (size_t i = 0; i < kSize; ++i) {
      hash = (hash ^ bytes[i]) * 0x100000001b3ULL;
    }
  };
  for (int i = 0; i < 64; ++i) {
    auto* from_malloc = opaque(static_cast<unsigned char*>(malloc(kSize)));
    auto* from_new = opaque(static_cast<unsigned char*>(::operator new(kSize)));
    mix(from_malloc);
    mix(from_new);
    free(from_malloc);
    ::operator delete(from_new);
  }
  return hash;
}

// For 256 blocks of 48 bytes, all live at once: the rank of each block's
// address among them, in allocation order.
std::vector<size_t> address_ranks() {
  constexpr size_t kCount = 256;
  std::vector<void*> blocks;
  blocks.reserve(kCount);
  for (size_t i = 0; i < kCount; ++i) {
    blocks.push_back(opaque(malloc(48)));
  }
  std::vector<size_t> order(kCount);
  std::iota(order.begin(), order.end(), 0);
  std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
    return std::less<void*>()(blocks[a], blocks[b]);
  });
  std::vector<size_t> ranks(kCount);
  for (size_t rank = 0; rank < kCount; ++rank) {
    ranks[order[rank]] = rank;
  }
  for (void* block : blocks) {
    free(block);
  }
  return ranks;
}

} // namespace

// Every entry point returns a block at least as large as the request, aligned
// as requested and, from 8 bytes up, to 8 bytes: the garbage fill stores 8-byte
// words. Requests ascend, so blocks cached for one request of a size class go
// on to serve larger requests of the same class.
TEST(MallocDebugTest, BlocksAreLargeEnoughAndAligned) {
  auto check = [](void* p, size_t size, size_t alignment, const char* what) {
    ASSERT_NE(p, nullptr) << what << "(" << size << ")";
    EXPECT_GE(malloc_usable_size(p), size) << what << "(" << size << ")";
    EXPECT_TRUE(is_aligned(p, std::max<size_t>(alignment, size >= 8 ? 8 : 1)))
        << what << "(" << size << ")";
  };
  for (size_t size : test_sizes()) {
    void* p = opaque(malloc(size));
    check(p, size, 1, "malloc");
    free(p);

    p = opaque(calloc(size, 1));
    check(p, size, 1, "calloc");
    free(p);

    p = opaque(::operator new(size));
    check(p, size, 1, "operator new");
    ::operator delete(p);

    p = opaque(::operator new[](size));
    check(p, size, 1, "operator new[]");
    ::operator delete[](p);

    for (size_t alignment : {16, 32, 64, 4096}) {
      p = opaque(memalign(alignment, size));
      check(p, size, alignment, "memalign");
      free(p);

      p = opaque(::operator new(size, std::align_val_t(alignment)));
      check(p, size, alignment, "aligned operator new");
      ::operator delete(p, std::align_val_t(alignment));

      p = nullptr;
      ASSERT_EQ(posix_memalign(&p, alignment, size), 0);
      check(opaque(p), size, alignment, "posix_memalign");
      free(p);

      p = opaque(aligned_alloc(alignment, round_up(size, alignment)));
      check(p, round_up(size, alignment), alignment, "aligned_alloc");
      free(p);
    }
  }
}

// The same, for blocks that stay live: blocks fetched for a 1,025-byte request
// must not go on to serve 2,000-byte requests of the same 2 KiB class.
TEST(MallocDebugTest, AlignedBlocksFitEveryRequestOfTheirClass) {
  std::vector<void*> blocks;
  for (int i = 0; i < 16; ++i) {
    void* small = opaque(memalign(64, 1025));
    void* large = opaque(memalign(64, 2000));
    ASSERT_NE(small, nullptr);
    ASSERT_NE(large, nullptr);
    EXPECT_GE(malloc_usable_size(large), 2000u);
    blocks.push_back(small);
    blocks.push_back(large);
  }
  for (void* block : blocks) {
    free(block);
  }
}

TEST(MallocDebugTest, CallocZeroesReusedMemory) {
  for (size_t size : {1, 7, 48, 1000, 5000, 70000}) {
    std::vector<unsigned char*> dirty;
    for (int i = 0; i < 16; ++i) {
      auto* p = opaque(static_cast<unsigned char*>(malloc(size)));
      ASSERT_NE(p, nullptr);
      std::fill(p, p + size, 0xa5);
      dirty.push_back(p);
    }
    for (auto* p : dirty) {
      free(p);
    }
    for (int i = 0; i < 16; ++i) {
      auto* p = opaque(static_cast<unsigned char*>(calloc(size, 1)));
      ASSERT_NE(p, nullptr);
      EXPECT_TRUE(std::all_of(p, p + size, [](unsigned char c) {
        return c == 0;
      })) << size;
      free(p);
    }
  }
}

TEST(MallocDebugTest, CallocRejectsOverflow) {
  errno = 0;
  void* p = calloc(opaque(SIZE_MAX / 2), 4);
  EXPECT_EQ(p, nullptr);
  EXPECT_EQ(errno, ENOMEM);
  free(p);
}

TEST(MallocDebugTest, PosixMemalignRejectsBadAlignments) {
  void* p = nullptr;
  // Not a power of two, and below the size of a pointer.
  EXPECT_EQ(posix_memalign(&p, opaque<size_t>(24), 16), EINVAL);
  EXPECT_EQ(posix_memalign(&p, opaque(sizeof(void*) / 2), 16), EINVAL);
  EXPECT_EQ(p, nullptr);
}

// Uninitialized memory from malloc and operator new holds garbage that depends
// on MALLOC_SEED, and only on it.
TEST(MallocDebugTest, GarbageDependsOnTheSeed) {
  const auto a = run_on_new_thread_with_seed("seed-a", hash_fresh_contents);
  const auto a_again =
      run_on_new_thread_with_seed("seed-a", hash_fresh_contents);
  const auto b = run_on_new_thread_with_seed("seed-b", hash_fresh_contents);
  EXPECT_EQ(a, a_again);
  EXPECT_NE(a, b);
}

// Blocks allocated one after another do not come in address order, and their
// order changes with MALLOC_SEED.
TEST(MallocDebugTest, AddressOrderIsShuffledByTheSeed) {
  const auto a = run_on_new_thread_with_seed("seed-a", address_ranks);
  const auto b = run_on_new_thread_with_seed("seed-b", address_ranks);
  std::vector<size_t> ascending(a.size());
  std::iota(ascending.begin(), ascending.end(), 0);
  const std::vector<size_t> descending(ascending.rbegin(), ascending.rend());
  EXPECT_NE(a, ascending);
  EXPECT_NE(a, descending);
  EXPECT_NE(a, b);
}

#if defined(MALLOC_DEBUG_JEMALLOC)

// jemalloc's sized operator delete, which libstdc++ calls with the size it
// asked for, files a block under the size class of that size. So every block
// must have exactly the class of its request (jemalloc aborts on a mismatch).
TEST(MallocDebugTest, BlocksHaveTheJemallocClassOfTheirRequest) {
  for (size_t size : test_sizes()) {
    if (size == 0) {
      continue;
    }
    void* p = opaque(::operator new(size));
    EXPECT_EQ(sallocx(p, 0), nallocx(size, 0)) << size;
    ::operator delete(p, size);

    p = opaque(::operator new(size, std::align_val_t(64)));
    EXPECT_EQ(sallocx(p, 0), nallocx(size, MALLOCX_ALIGN(64))) << size;
    ::operator delete(p, size, std::align_val_t(64));

    p = opaque(malloc(size));
    EXPECT_EQ(sallocx(p, 0), nallocx(size, 0)) << size;
    free(p);
  }
}

// Shared libraries such as libstdc++ allocate through the operator new that the
// executable exports, which must be this allocator's.
TEST(MallocDebugTest, ExportsItsOperatorNew) {
  EXPECT_EQ(dlsym(RTLD_DEFAULT, "_Znwm"),
            reinterpret_cast<void*>(&malloc_debug_new));
}

#endif

#else

TEST(MallocDebugTest, NotLinked) {
  GTEST_SKIP() << "this build does not link MallocDebug";
}

#endif
