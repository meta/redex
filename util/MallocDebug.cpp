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
 * It does two things, both driven by MALLOC_SEED:
 *  - An allocation of up to kMaxCachedSize bytes is served from one of several
 *    blocks of its size class, picked at random, so the relative order of
 *    addresses changes from seed to seed.
 *  - malloc'ed (not calloc'ed) memory is filled with garbage, so a read of
 *    uninitialized memory yields a seed-dependent value.
 *
 * It sits on every allocation of the run, so it is built to cost little on top
 * of the allocator below it: the garbage is a Weyl sequence (one add and one
 * store per 8 bytes) from a per-allocation random start, and the per-thread
 * caches are flat arrays indexed by size class.
 *
 * The allocator below is jemalloc when the build defines MALLOC_DEBUG_JEMALLOC,
 * else the system allocator. With jemalloc, the binary links jemalloc, which
 * defines malloc and operator new itself, and the linker takes them over (see
 * malloc_debug_library in build_defs.bzl):
 *  - C malloc and friends through --wrap: the calls of statically linked code
 *    reach the __wrap_ functions here, which allocate with jemalloc's own
 *    malloc (__real_malloc) and its fast path. Calls from shared libraries
 *    (libc, the dynamic loader) still reach jemalloc directly.
 *  - Every allocating operator new through --defsym, which points the name at
 *    the malloc_debug_new function here. The binary exports the name, so
 *    libstdc++ allocates through it too.
 * free, realloc and operator delete stay jemalloc's.
 *
 * redex-all-malloc-dbg is also the only binary built with
 * REDEX_PERTURB_UNORDERED=1 (see build_defs.bzl), which scrambles Unordered*
 * iteration order per container per run. So a difference between two runs can
 * equally well be an iteration-order dependence rather than a pointer-value
 * one. REDEX_PERTURB_SEED varies (or, best-effort, pins) that second source the
 * way MALLOC_SEED does the first; to tell the two apart, hold one seed fixed
 * while varying the other.
 */

#include <algorithm>
#include <array>
#include <bit>
#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <new>

#if defined(MALLOC_DEBUG_JEMALLOC)

#include <jemalloc/jemalloc.h>

extern "C" {
void* __real_malloc(size_t size); // NOLINT(bugprone-reserved-identifier)
// NOLINTNEXTLINE(bugprone-reserved-identifier)
void* __real_calloc(size_t nelem, size_t elsize);
}

namespace {

void* backend_malloc(size_t size) { return __real_malloc(size); }
void* backend_calloc(size_t nelem, size_t elsize) {
  return __real_calloc(nelem, elsize);
}
// Requires a power-of-two alignment.
void* backend_memalign(size_t alignment, size_t size) {
  return mallocx(size == 0 ? 1 : size, MALLOCX_ALIGN(alignment));
}

} // namespace

#else

#ifdef __APPLE__
#include <dlfcn.h>

typedef void* (*MallocFn)(size_t);
static auto libc_malloc =
    reinterpret_cast<MallocFn>(dlsym(RTLD_NEXT, "malloc"));
typedef void* (*CallocFn)(size_t, size_t);
static auto libc_calloc =
    reinterpret_cast<CallocFn>(dlsym(RTLD_NEXT, "calloc"));
typedef void* (*MemalignFn)(size_t, size_t);
static auto libc_memalign =
    reinterpret_cast<MemalignFn>(dlsym(RTLD_NEXT, "memalign"));
#endif

#ifdef __linux__
extern "C" {
extern void* __libc_malloc(size_t size); // NOLINT(bugprone-reserved-identifier)
// NOLINTNEXTLINE(bugprone-reserved-identifier)
extern void* __libc_calloc(size_t nelem, size_t elsize);
// NOLINTNEXTLINE(bugprone-reserved-identifier)
extern void* __libc_memalign(size_t alignment, size_t size);
}

static auto libc_malloc = __libc_malloc; // NOLINT(bugprone-reserved-identifier)
static auto libc_calloc = __libc_calloc; // NOLINT(bugprone-reserved-identifier)
// NOLINTNEXTLINE(bugprone-reserved-identifier)
static auto libc_memalign = __libc_memalign;
#endif

namespace {

void* backend_malloc(size_t size) { return libc_malloc(size); }
void* backend_calloc(size_t nelem, size_t elsize) {
  return libc_calloc(nelem, elsize);
}
void* backend_memalign(size_t alignment, size_t size) {
  return libc_memalign(alignment, size);
}

} // namespace

#endif

namespace {

uint64_t splitmix64(uint64_t& state) {
  uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

// FNV-1a of MALLOC_SEED, or of a fixed string when it is unset.
uint64_t seed_from_env() {
  const char* seed = getenv("MALLOC_SEED");
  if (seed == nullptr) {
    seed = "wharblegarbl";
  }
  uint64_t hash = 0xcbf29ce484222325ULL;
  for (const char* c = seed; *c != '\0'; ++c) {
    hash ^= static_cast<unsigned char>(*c);
    hash *= 0x100000001b3ULL;
  }
  return hash;
}

// Fills [ptr, ptr + size) with a Weyl sequence starting at `start`: every
// 8-byte word differs from its neighbors and depends on the seed, at the cost
// of one add and one store per word. The word stores need `ptr` to be 8-byte
// aligned whenever `size` is at least 8. Both allocators below provide that,
// whatever the block's size: the system allocator aligns blocks to 16 bytes on
// 64-bit Linux and macOS, and jemalloc aligns them to at least 8 bytes (its
// smallest size class).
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

// Larger requests are not randomized: they are still filled with garbage, but
// served straight by the allocator below. Caching them costs far more memory
// than it buys: a thread keeps every spare block of every class it ever used.
constexpr unsigned kMaxCachedLog2 = 16;
constexpr size_t kMaxCachedSize = size_t{1} << kMaxCachedLog2;

// Class indices: one per multiple of 8 up to 1 KiB, then 8 per power of two.
constexpr unsigned kSmallMaxLog2 = 10;
constexpr size_t kSmallMax = size_t{1} << kSmallMaxLog2;
constexpr size_t kSmallStep = 8;
constexpr unsigned kSubClassesLog2 = 3;
constexpr size_t kSubClasses = size_t{1} << kSubClassesLog2;
constexpr size_t kNumClasses =
    kSmallMax / kSmallStep + (kMaxCachedLog2 - kSmallMaxLog2) * kSubClasses;

// The index of a class size of at most kMaxCachedSize. Distinct for any two
// sizes that are multiples of 8 up to 1 KiB, or that differ in their top four
// bits above it.
size_t class_index(size_t class_size) {
  if (class_size <= kSmallMax) {
    return (class_size - 1) / kSmallStep;
  }
  const unsigned lg =
      63 - std::countl_zero(static_cast<uint64_t>(class_size - 1));
  const size_t sub = ((class_size - 1) >> (lg - kSubClassesLog2)) - kSubClasses;
  return kSmallMax / kSmallStep + (lg - kSmallMaxLog2) * kSubClasses + sub;
}

// The size of the blocks serving a request of `size` bytes: the request
// rounded up to a size the allocator below would hand out anyway.
size_t class_size([[maybe_unused]] size_t size,
                  [[maybe_unused]] size_t alignment) {
#if defined(MALLOC_DEBUG_JEMALLOC)
  // jemalloc's own class. Besides costing no padding, this keeps C++ sized
  // deletes valid: whichever request a block serves, its size maps to the
  // block's class.
  return nallocx(size == 0 ? 1 : size,
                 alignment == 0 ? 0 : MALLOCX_ALIGN(alignment));
#else
  // Up to 1 KiB, 16-byte granules minus glibc's 8-byte chunk header (the
  // smallest being 24); then 8 sizes per power of two, so that rounding up
  // wastes at most 1/8 of a block.
  constexpr size_t kGranule = 16;
  constexpr size_t kChunkHeader = 8;
  if (size <= kSmallMax - kChunkHeader) {
    const size_t chunk = (std::max(size, kGranule + kChunkHeader) +
                          kChunkHeader + kGranule - 1) &
                         ~(kGranule - 1);
    return chunk - kChunkHeader;
  }
  const unsigned lg = 63 - std::countl_zero(static_cast<uint64_t>(size - 1));
  const unsigned shift = lg - kSubClassesLog2;
  return (((size - 1) >> shift) + 1) << shift;
#endif
}

constexpr size_t kBlocks = 8;

struct Slot {
  std::array<void*, kBlocks> blocks{};
  size_t count{0};
  size_t class_size{0};

  void release() {
    for (size_t i = 0; i < count; ++i) {
      free(blocks[i]);
    }
    count = 0;
  }
};

using Slots = std::array<Slot, kNumClasses>;

// One of the slot's blocks, picked at random after topping the slot up.
template <typename Alloc>
void* take(Slot& slot, size_t class_size, uint64_t rand, Alloc alloc) {
  if (slot.class_size != class_size) {
    slot.release();
    slot.class_size = class_size;
  }
  while (slot.count < kBlocks) {
    void* block = alloc(class_size);
    if (block == nullptr) {
      break;
    }
    slot.blocks[slot.count++] = block;
  }
  if (slot.count == 0) {
    return nullptr;
  }
  const size_t idx = rand % slot.count;
  void* block = slot.blocks[idx];
  slot.blocks[idx] = slot.blocks[--slot.count];
  return block;
}

// Alignments above malloc's own get their own caches, up to kMaxAlignedLog2.
// Larger alignments are not randomized.
constexpr size_t kMallocAlignment = alignof(std::max_align_t);
constexpr unsigned kMinAlignedLog2 = std::countr_zero(kMallocAlignment) + 1;
constexpr unsigned kMaxAlignedLog2 = 15;

class MallocDebug {
 public:
  constexpr MallocDebug() = default;

  MallocDebug(const MallocDebug&) = delete;
  MallocDebug& operator=(const MallocDebug&) = delete;

  ~MallocDebug() {
    for (auto& slot : m_slots) {
      slot.release();
    }
    for (auto*& slots : m_aligned_slots) {
      if (slots != nullptr) {
        for (auto& slot : *slots) {
          slot.release();
        }
        free(slots);
        slots = nullptr;
      }
    }
  }

  void* malloc(size_t size) noexcept {
    const uint64_t rand = next_rand();
    void* ptr = nullptr;
    if (size > kMaxCachedSize) {
      ptr = backend_malloc(size);
    } else {
      const size_t cs = class_size(size, 0);
      ptr = take(m_slots[class_index(cs)], cs, rand,
                 [](size_t s) { return backend_malloc(s); });
    }
    if (ptr != nullptr) {
      fill_garbage(ptr, size, rand);
    }
    return ptr;
  }

  void* calloc(size_t nelem, size_t elsize) noexcept {
    size_t size = 0;
    if (__builtin_mul_overflow(nelem, elsize, &size)) {
      errno = ENOMEM;
      return nullptr;
    }
    if (size > kMaxCachedSize) {
      return backend_calloc(nelem, elsize);
    }
    const size_t cs = class_size(size, 0);
    void* ptr = take(m_slots[class_index(cs)], cs, next_rand(),
                     [](size_t s) { return backend_malloc(s); });
    if (ptr != nullptr) {
      memset(ptr, 0, size);
    }
    return ptr;
  }

  // Requires a power-of-two alignment.
  void* memalign(size_t alignment, size_t size) noexcept {
    if (alignment <= kMallocAlignment) {
      // A block of at least `alignment` bytes is aligned to it.
      return malloc(std::max(size, alignment));
    }
    const uint64_t rand = next_rand();
    Slots* slots = aligned_slots(alignment);
    void* ptr = nullptr;
    if (slots == nullptr || size > kMaxCachedSize) {
      ptr = backend_memalign(alignment, size);
    } else {
      const size_t cs = class_size(size, alignment);
      ptr = take(
          (*slots)[class_index(std::min(cs, kMaxCachedSize))], cs, rand,
          [alignment](size_t s) { return backend_memalign(alignment, s); });
    }
    if (ptr != nullptr) {
      fill_garbage(ptr, size, rand);
    }
    return ptr;
  }

 private:
  uint64_t next_rand() {
    if (!m_seeded) {
      m_rand_state = seed_from_env();
      m_seeded = true;
    }
    return splitmix64(m_rand_state);
  }

  // The caches for a power-of-two alignment in (kMallocAlignment,
  // 2^kMaxAlignedLog2], created on first use, else nullptr.
  Slots* aligned_slots(size_t alignment) {
    if (alignment > (size_t{1} << kMaxAlignedLog2)) {
      return nullptr;
    }
    auto*& slots =
        m_aligned_slots[std::countr_zero(alignment) - kMinAlignedLog2];
    if (slots == nullptr) {
      // Zeroed memory is a valid, empty Slots.
      slots = static_cast<Slots*>(backend_calloc(1, sizeof(Slots)));
    }
    return slots;
  }

  Slots m_slots{};
  std::array<Slots*, kMaxAlignedLog2 - kMinAlignedLog2 + 1> m_aligned_slots{};
  uint64_t m_rand_state{0};
  bool m_seeded{false};
};

thread_local MallocDebug malloc_debug;
bool shutdown{false};

void* debug_malloc(size_t size) {
  return shutdown ? backend_malloc(size) : malloc_debug.malloc(size);
}

void* debug_calloc(size_t nelem, size_t elsize) {
  return shutdown ? backend_calloc(nelem, elsize)
                  : malloc_debug.calloc(nelem, elsize);
}

void* debug_memalign(size_t alignment, size_t size) {
  if (!std::has_single_bit(alignment)) {
    errno = EINVAL;
    return nullptr;
  }
  return shutdown ? backend_memalign(alignment, size)
                  : malloc_debug.memalign(alignment, size);
}

int debug_posix_memalign(void** memptr, size_t alignment, size_t size) {
  if (!std::has_single_bit(alignment) || alignment < sizeof(void*)) {
    return EINVAL;
  }
  void* ptr = debug_memalign(alignment, size);
  if (ptr == nullptr) {
    return ENOMEM;
  }
  *memptr = ptr;
  return 0;
}

} // namespace

#if defined(MALLOC_DEBUG_JEMALLOC)

namespace {

void* checked(void* ptr) {
  if (ptr == nullptr) {
    throw std::bad_alloc();
  }
  return ptr;
}

} // namespace

// The --wrap targets for C malloc and friends, and the --defsym targets for
// operator new. operator delete is jemalloc's: it frees all of these blocks,
// and serves sized deletes right because blocks are cached by jemalloc class.
// NOLINTBEGIN(bugprone-reserved-identifier)
extern "C" {

void* __wrap_malloc(size_t size) { return debug_malloc(size); }

void* __wrap_calloc(size_t nmemb, size_t size) {
  return debug_calloc(nmemb, size);
}

void* __wrap_memalign(size_t alignment, size_t size) {
  return debug_memalign(alignment, size);
}

void* __wrap_aligned_alloc(size_t alignment, size_t size) {
  return debug_memalign(alignment, size);
}

int __wrap_posix_memalign(void** memptr, size_t alignment, size_t size) {
  return debug_posix_memalign(memptr, alignment, size);
}

// operator new(size_t)
void* malloc_debug_new(size_t size) { return checked(debug_malloc(size)); }
// operator new[](size_t)
void* malloc_debug_new_array(size_t size) {
  return checked(debug_malloc(size));
}
// operator new(size_t, const std::nothrow_t&)
void* malloc_debug_new_nothrow(size_t size, const std::nothrow_t&) noexcept {
  return debug_malloc(size);
}
// operator new[](size_t, const std::nothrow_t&)
void* malloc_debug_new_array_nothrow(size_t size,
                                     const std::nothrow_t&) noexcept {
  return debug_malloc(size);
}
// operator new(size_t, std::align_val_t)
void* malloc_debug_new_aligned(size_t size, std::align_val_t alignment) {
  return checked(debug_memalign(static_cast<size_t>(alignment), size));
}
// operator new[](size_t, std::align_val_t)
void* malloc_debug_new_array_aligned(size_t size, std::align_val_t alignment) {
  return checked(debug_memalign(static_cast<size_t>(alignment), size));
}
// operator new(size_t, std::align_val_t, const std::nothrow_t&)
void* malloc_debug_new_aligned_nothrow(size_t size,
                                       std::align_val_t alignment,
                                       const std::nothrow_t&) noexcept {
  return debug_memalign(static_cast<size_t>(alignment), size);
}
// operator new[](size_t, std::align_val_t, const std::nothrow_t&)
void* malloc_debug_new_array_aligned_nothrow(size_t size,
                                             std::align_val_t alignment,
                                             const std::nothrow_t&) noexcept {
  return debug_memalign(static_cast<size_t>(alignment), size);
}

} // extern "C"
// NOLINTEND(bugprone-reserved-identifier)

#else

extern "C" {

void* malloc(size_t size) { return debug_malloc(size); }

void* calloc(size_t nmemb, size_t size) { return debug_calloc(nmemb, size); }

void* memalign(size_t alignment, size_t bytes) {
  return debug_memalign(alignment, bytes);
}

int posix_memalign(void** memptr, size_t alignment, size_t size) {
  return debug_posix_memalign(memptr, alignment, size);
}

} // extern "C"

#endif

namespace malloc_debug {

void set_shutdown() { shutdown = true; }

} // namespace malloc_debug
