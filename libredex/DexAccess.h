/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <vector>

// clang-format off
#define ACCESSFLAGS                         \
  AF(PUBLIC,       public,           0x1)   \
  AF(PRIVATE,      private,          0x2)   \
  AF(PROTECTED,    protected,        0x4)   \
  AF(STATIC,       static,           0x8)   \
  AF(FINAL,        final,           0x10)   \
  AF(SYNCHRONIZED, synchronized,    0x20)   \
  AF(VOLATILE,     volatile,        0x40)   \
  AF(BRIDGE,       bridge,          0x40)   \
  AF(TRANSIENT,    transient,       0x80)   \
  AF(VARARGS,      varargs,         0x80)   \
  AF(NATIVE,       native,         0x100)   \
  AF(INTERFACE,    interface,      0x200)   \
  AF(ABSTRACT,     abstract,       0x400)   \
  AF(STRICT,       strict,         0x800)   \
  AF(SYNTHETIC,    synthetic,     0x1000)   \
  AF(ANNOTATION,   annotation,    0x2000)   \
  AF(ENUM,         enum,          0x4000)   \
  AF(MODULE,       module,        0x8000)   \
  AF(CONSTRUCTOR,  constructor,  0x10000)   \
  AF(DECLARED_SYNCHRONIZED, declared_synchronized, 0x20000)
// clang-format on

enum DexAccessFlags : uint32_t {
#define AF(uc, lc, val) ACC_##uc = (val),
  ACCESSFLAGS
#undef AF
};

inline DexAccessFlags operator&(const DexAccessFlags a,
                                const DexAccessFlags b) {
  return (DexAccessFlags)((uint32_t)a & (uint32_t)b);
}

inline DexAccessFlags operator|(const DexAccessFlags a,
                                const DexAccessFlags b) {
  return (DexAccessFlags)((uint32_t)a | (uint32_t)b);
}

inline DexAccessFlags& operator|=(DexAccessFlags& a, const DexAccessFlags b) {
  a = a | b;
  return a;
}

inline DexAccessFlags operator~(const DexAccessFlags a) {
  return (DexAccessFlags)(~(uint32_t)a);
}

#define AF(uc, lc, val)                       \
  inline bool is_##lc(DexAccessFlags flags) { \
    return (flags & ACC_##uc) == ACC_##uc;    \
  }                                           \
                                              \
  template <class DexMember>                  \
  bool is_##lc(DexMember* m) {                \
    return is_##lc(m->get_access());          \
  }
ACCESSFLAGS
#undef AF

//
// DexAccessFlags visibility accessors
//

const DexAccessFlags VISIBILITY_MASK =
    (ACC_PUBLIC | ACC_PRIVATE | ACC_PROTECTED);

inline bool is_package_private(DexAccessFlags flags) {
  return (flags & VISIBILITY_MASK) == 0;
}

template <class DexMember>
bool is_package_private(DexMember* m) {
  return is_package_private(m->get_access());
}

template <class DexMember>
bool is_public_or_protected(DexMember* m) {
  return m->get_access() & (ACC_PUBLIC | ACC_PROTECTED);
}

// Only looking at the public, protected and private bits.
template <typename DexMember>
DexAccessFlags get_visibility(const DexMember* member) {
  return member->get_access() & VISIBILITY_MASK;
}

class DexClass;
using DexClasses = std::vector<DexClass*>;

/**
 * Make the class, all its fields, and its static methods and constructors
 * public: changes that need no opcode change. Its other direct methods keep
 * their access, and so do its virtual methods; loosen_access_modifier(classes)
 * also handles virtual methods.
 */
void loosen_access_modifier_except_vmethods(DexClass* clazz);

/*
 * Loosen access modifier of classes and @InnerClass annotations without needing
 * change opcodes.
 * Relies on L13: the InnerClass accessFlags that Class.getModifiers() reports
 * for a nested class become public.
 */
void loosen_access_modifier(const DexClasses& classes);

// Relies on L13: reflection on the class or member sees public instead of the
// access the input declares. For a nested class, Class.getModifiers() reads
// the InnerClass accessFlags, which only loosen_access_modifier updates.
template <class DexMember>
void set_public(DexMember* m) {
  m->set_access((m->get_access() & ~VISIBILITY_MASK) | ACC_PUBLIC);
}

template <class DexMember>
void set_private(DexMember* m) {
  m->set_access((m->get_access() & ~VISIBILITY_MASK) | ACC_PRIVATE);
}

template <class DexMember>
void set_final(DexMember* m) {
  m->set_access(m->get_access() | ACC_FINAL);
}

template <class DexMember>
void set_public_final(DexMember* m) {
  m->set_access((m->get_access() & ~VISIBILITY_MASK) | ACC_PUBLIC | ACC_FINAL);
}

template <class DexMember>
void set_package_private(DexMember* m) {
  m->set_access(m->get_access() & ~VISIBILITY_MASK);
}

inline bool check_required_access_flags(const DexAccessFlags required_set,
                                        const DexAccessFlags access_flags) {
  const DexAccessFlags access_mask = ACC_PUBLIC | ACC_PRIVATE | ACC_PROTECTED;
  const DexAccessFlags required_set_flags = required_set & ~access_mask;
  const DexAccessFlags required_one_set_flags = required_set & access_mask;
  return (required_set_flags & ~access_flags) == 0 &&
         (required_one_set_flags == 0 ||
          (required_one_set_flags & access_flags) != 0);
}

inline bool check_required_unset_access_flags(
    const DexAccessFlags required_unset, const DexAccessFlags access_flags) {
  return (required_unset & access_flags) == 0;
}

inline bool access_matches(const DexAccessFlags required_set,
                           const DexAccessFlags required_unset,
                           const DexAccessFlags access_flags) {
  return check_required_access_flags(required_set, access_flags) &&
         check_required_unset_access_flags(required_unset, access_flags);
}
