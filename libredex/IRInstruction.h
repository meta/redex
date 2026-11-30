/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <boost/range/iterator_range_core.hpp>
#include <limits>
#include <memory>
#include <string>
#include <vector>

#include "Debug.h"
#include "DexSignaturePolymorphicRef.h"
#include "IROpcode.h"

class DexCallSite;
class DexFieldRef;
class DexMethodHandle;
class DexMethodRef;
class DexOpcodeData;
class DexProto;
class DexString;
class DexType;

/*
 * Our IR is very similar to the Dalvik instruction set, but with a few tweaks
 * to make it easier to analyze and manipulate. Key differences are:
 *
 * 1. Registers of arbitrary size can be addressed. For example, neg-int is no
 *    longer limited to addressing registers < 16. The expectation is that the
 *    register allocator will sort things out.
 *
 * 2. 2addr opcodes do not exist in IROpcode. Not aliasing src and dest values
 *    simplifies analyses.
 *
 * 3. range instructions do not exist in IROpcode. invoke-* instructions in our
 *    IR are not constrained in their number of src operands.
 *
 * 4. invoke-* instructions no longer reference both halves of a wide register.
 *    I.e. our IR represents them like `invoke-static {v0} LFoo;.bar(J)V` even
 *    though the Dex format will represent that as
 *    `invoke-static {v0, v1} LFoo;.bar(J)V`. All other instructions in the Dex
 *    format only refer to the lower half of a wide pair, so this makes things
 *    uniform.
 *
 * 5. Any opcode that can both throw and write to a dest register is split into
 *    two separate pieces in our IR: one piece that may throw but does not
 *    write to a dest, and one move-result-pseudo instruction that writes to a
 *    dest but does not throw. This makes accurate liveness analysis easy.
 *    This is elaborated further below.
 *
 * 6. check-cast also has a move-result-pseudo suffix. check-cast has a side
 *    effect in the runtime verifier when the cast succeeds. The runtime
 *    verifier updates the type in the source register to its more specific
 *    type. As such, for many analyses, it is semantically equivalent to
 *    creating a new value. By representing the opcode in our IR as having a
 *    dest field via move-result-pseudo, these analyses can be simplified by
 *    not having to treat check-cast as a special case.
 *
 *    See this link for the relevant verifier code:
 *    androidxref.com/7.1.1_r6/xref/art/runtime/verifier/method_verifier.cc#2383
 *
 * 7. payload instructions no longer exist. fill-array-data-payload is attached
 *    directly to the fill-array-data instruction that references it.
 *    {packed, sparse}-switch-payloads are represented by MFLOW_TARGET entries
 *    in the IRCode instruction stream.
 *
 * 8. There is only one type of switch. Sparse switches and packed switches are
 *    both represented as the single `switch` IR opcode. Lowering will choose
 *    the better option.
 *
 * Background behind move-result-pseudo
 * ====================================
 * Opcodes that write to a register (say v0) but may also throw are somewhat
 * tricky to handle. Our dataflow analyses must consider v0 to be written
 * only if the opcode does not end up throwing.
 *
 * For example, say we have the following Dex code:
 *
 *   sget-object v1 <some field of type LQux;>
 *   const v0 #0
 *   start try block
 *   iget-object v0 v1 LQux;.a:LFoo;
 *   return-void
 *   // end try block
 *
 *   // exception handler
 *   invoke-static {v0} LQux;.a(LFoo;)V
 *
 * If `iget-object` throws, it will not have written to v0, so the `const` is
 * necessary to ensure that v0 is always initialized when control flow reaches
 * B2. In other words, v0 must be live-out at `const v0 #0`.
 *
 * Prior to this diff, we dealt with this by putting any potentially throwing
 * opcodes in the subsequent basic block when converting from Dex to IR:
 *
 *   B0:
 *     sget-object v1 <some field of type LQux;>
 *     const v0 #0
 *   B1: <throws to B2> // v1 is live-in here
 *     iget-object v0 v1 LQux;.a:LFoo;
 *     return-void
 *   B2: <catches exceptions from B1>
 *     invoke-static {v0} LQux;.a(LFoo;)V
 *
 * This way, straightforward liveness analysis will consider v0 to be
 * live-out at `const`. Obviously, this is still somewhat inaccurate: we end
 * up considering v1 as live-in at B1 when it should really be dead. Being
 * conservative about liveness generally doesn't create wrong behavior, but
 * can result in poorer optimizations.
 *
 * With move-result-pseudo, the above example will be represented as follows:
 *
 *   B0:
 *     sget-object v1 <some field of type LQux;>
 *     const v0 #0
 *     iget-object v1 LQux;.a:LFoo;
 *   B1: <throws to B2> // no registers are live-in here
 *     move-result-pseudo-object v0
 *     return-void
 *   B2: <catches exceptions from B1>
 *     invoke-static {v0} LQux;.a(LFoo;)V
 */
using reg_t = uint32_t;
using src_index_t = uint16_t;

// Index to a method parameter. Used in an invoke instruction.
using param_index_t = src_index_t;

// We use this special register to denote the result of a method invocation or a
// filled-array creation. If the result is a wide value, RESULT_REGISTER + 1
// holds the second component of the result.
constexpr reg_t RESULT_REGISTER = std::numeric_limits<reg_t>::max() - 1;

class IRInstruction final {
 public:
  explicit IRInstruction(IROpcode op);
  IRInstruction(const IRInstruction&);
  IRInstruction& operator=(const IRInstruction&);
  ~IRInstruction();

  /*
   * Ensures that wide registers only have their first register referenced
   * in the srcs list. This only affects invoke-* instructions.
   */
  [[nodiscard]] bool normalize_registers(std::string* error_msg = nullptr);
  /*
   * Ensures that wide registers have both registers in the pair referenced
   * in the srcs list.
   */
  void denormalize_registers();

  /*
   * Estimates the number of 16-bit code units required to encode this
   * IRInstruction; lowering and dex layout determine the real encoding. A
   * dex opcode counts the size of one fixed dex form (opcode::to_dex_opcode),
   * whatever its registers, literal or branch distance turn out to need. So
   * a const counts 3 (const, even where const/4 fits), a move 1 (even where
   * move/16 is needed), a goto 1, a switch 3 (sparse-switch); switch and
   * fill-array-data payloads are not counted. A write barrier counts as an
   * invoke-static; r-const, injection-id and unreachable count 3, 2 and 1;
   * other internal opcodes count 0.
   */
  uint16_t size() const;

  bool operator==(const IRInstruction&) const;

  bool operator!=(const IRInstruction& that) const { return !(*this == that); }

  bool has_string() const {
    return opcode::ref(m_opcode) == opcode::Ref::String;
  }

  bool has_type() const { return opcode::ref(m_opcode) == opcode::Ref::Type; }

  bool has_field() const { return opcode::ref(m_opcode) == opcode::Ref::Field; }

  // The five invokes that call the method they name. `invoke-polymorphic` also
  // names a method, but calls whatever its method handle refers to; see
  // has_signature_polymorphic().
  bool has_method() const {
    return opcode::ref(m_opcode) == opcode::Ref::Method;
  }

  bool has_signature_polymorphic() const {
    return opcode::ref(m_opcode) == opcode::Ref::SignaturePolymorphic;
  }

  bool has_literal() const {
    return opcode::ref(m_opcode) == opcode::Ref::Literal;
  }
  bool has_callsite() const {
    return opcode::ref(m_opcode) == opcode::Ref::CallSite;
  }
  bool has_methodhandle() const {
    return opcode::ref(m_opcode) == opcode::Ref::MethodHandle;
  }

  bool has_data() const { return opcode::ref(m_opcode) == opcode::Ref::Data; }

  bool has_proto() const { return opcode::ref(m_opcode) == opcode::Ref::Proto; }

  /*
   * Number of registers used.
   */
  bool has_dest() const { return opcode_impl::has_dest(m_opcode); }

  size_t srcs_size() const;

  bool has_move_result_pseudo() const {
    return opcode_impl::has_move_result_pseudo(m_opcode);
  }

  bool has_move_result() const {
    return opcode::writes_result_register(m_opcode);
  }

  bool has_move_result_any() const {
    return has_move_result() || has_move_result_pseudo();
  }

  bool has_contiguous_range_srcs_denormalized() const {
    if (srcs_size() == 0) {
      return true;
    }
    auto last = src(0);
    for (size_t i = 1; i < srcs_size(); ++i) {
      if (src(i) - last != 1) {
        return false;
      }
      last = src(i);
    }
    return true;
  }

  /*
   * Information about operands.
   */

  // Whether source `i` of a normal-form invoke holds a wide value. Each
  // parameter has one source, even when wide (point 4 above). Source 0 is the
  // receiver when there is one, and it is never wide.
  bool invoke_src_is_wide(src_index_t i) const;

  bool src_is_wide(src_index_t i) const;
  bool dest_is_wide() const {
    always_assert(has_dest());
    return opcode_impl::dest_is_wide(m_opcode);
  }
  bool dest_is_object() const {
    always_assert(has_dest());
    return opcode_impl::dest_is_object(m_opcode);
  }
  bool is_wide() const {
    for (size_t i = 0; i < srcs_size(); i++) {
      if (src_is_wide(i)) {
        return true;
      }
    }
    return has_dest() && dest_is_wide();
  }

  /*
   * Accessors for logical parts of the instruction.
   */
  IROpcode opcode() const { return m_opcode; }
  reg_t dest() const {
    always_assert_log(has_dest(), "No dest for %s", show_opcode().c_str());
    return m_dest;
  }
  reg_t src(src_index_t i) const;

 private:
  using reg_range_super = boost::iterator_range<const reg_t*>;

 public:
  class reg_range : public reg_range_super {
    // Remove the bool conversion operator. It's too surprising and error-prone.
    operator bool() const = delete;
    // inherit the constructors
    using reg_range_super::reg_range_super;

   public:
    explicit reg_range(const std::vector<reg_t>& srcs)
        : reg_range_super(srcs.data(), srcs.data() + srcs.size()) {}
  };
  // Provides a read-only view into the source registers
  reg_range srcs() const;
  // Provides a copy of the source registers
  std::vector<reg_t> srcs_copy() const;
  IRInstruction* set_srcs(const reg_range&);
  IRInstruction* set_srcs(const std::vector<reg_t>& srcs) {
    return set_srcs(reg_range(srcs));
  }

  /*
   * Setters for logical parts of the instruction.
   */
  IRInstruction* set_opcode(IROpcode op) {
    m_opcode = op;
    return this;
  }
  IRInstruction* set_dest(reg_t reg) {
    always_assert(has_dest());
    m_dest = reg;
    return this;
  }
  IRInstruction* set_src(src_index_t i, reg_t reg);
  IRInstruction* set_srcs_size(size_t count);

  int64_t get_literal() const {
    always_assert(has_literal());
    return static_cast<int64_t>(m_literal);
  }

  IRInstruction* set_literal(int64_t literal) {
    always_assert(has_literal());
    m_literal = literal;
    return this;
  }

  const DexString* get_string() const {
    always_assert(has_string());
    return m_string;
  }

  IRInstruction* set_string(const DexString* str) {
    always_assert(has_string());
    m_string = str;
    return this;
  }

  const DexType* get_type() const {
    always_assert(has_type());
    return m_type;
  }

  IRInstruction* set_type(const DexType* type) {
    always_assert(has_type());
    m_type = type;
    return this;
  }

  DexFieldRef* get_field() const {
    always_assert(has_field());
    return m_field;
  }

  IRInstruction* set_field(DexFieldRef* field) {
    always_assert(has_field());
    m_field = field;
    return this;
  }

  DexMethodRef* get_method() const {
    always_assert(has_method());
    return m_method;
  }

  IRInstruction* set_method(DexMethodRef* method) {
    always_assert(has_method());
    m_method = method;
    return this;
  }

  // The prototype of an invoke's call site: the types of the arguments after
  // the receiver, if any, and of the result. It is the callee's prototype for
  // the invokes that name the method they call, the recorded call-site
  // prototype for `invoke-polymorphic`, and the call site's method type for
  // `invoke-custom`.
  DexProto* get_callsite_proto() const;

  // Whether an invoke's first source is a receiver that its call-site
  // prototype does not list: the object for an instance method, and the method
  // handle or var handle for `invoke-polymorphic`.
  bool invoke_has_receiver() const {
    always_assert(opcode::is_an_invoke(m_opcode));
    return !opcode::is_invoke_static(m_opcode) &&
           !opcode::is_invoke_custom(m_opcode);
  }

  // The type an invoke's source `i` must have: the class of the method for a
  // receiver, otherwise the argument type from the call-site prototype.
  const DexType* get_invoke_src_type(src_index_t i) const;

  // The number of sources a normalized invoke has: the receiver, if any, and
  // one for each argument of its call-site prototype.
  size_t invoke_srcs_size() const;

  // The method and call-site prototype of an `invoke-polymorphic`. It is
  // interned, so equal pairs are the same object.
  const DexSignaturePolymorphicRef* get_signature_polymorphic() const {
    always_assert(has_signature_polymorphic());
    always_assert(m_signature_polymorphic != nullptr);
    return m_signature_polymorphic;
  }

  IRInstruction* set_signature_polymorphic(DexMethodRef* method,
                                           DexProto* callsite_proto) {
    always_assert(has_signature_polymorphic());
    m_signature_polymorphic =
        DexSignaturePolymorphicRef::make(method, callsite_proto);
    return this;
  }

  DexCallSite* get_callsite() const {
    always_assert(has_callsite());
    return m_callsite;
  }

  IRInstruction* set_callsite(DexCallSite* callsite) {
    always_assert(has_callsite());
    m_callsite = callsite;
    return this;
  }

  DexMethodHandle* get_methodhandle() const {
    always_assert(has_methodhandle());
    return m_methodhandle;
  }

  IRInstruction* set_methodhandle(DexMethodHandle* methodhandle) {
    always_assert(has_methodhandle());
    m_methodhandle = methodhandle;
    return this;
  }

  DexOpcodeData* get_data() const {
    always_assert(has_data());
    return m_data;
  }

  IRInstruction* set_data(std::unique_ptr<DexOpcodeData> data);

  DexProto* get_proto() const {
    always_assert(has_proto());
    return m_proto;
  }

  IRInstruction* set_proto(DexProto* proto) {
    always_assert(has_proto());
    m_proto = proto;
    return this;
  }

  // The strings the instruction holds, the same as its lowered form reports:
  // a const-string's string, a call site's strings, and the shorty of a method
  // type, whether a const-method-type's or the call-site prototype of an
  // invoke-polymorphic. The strings of the methods, fields and types it refers
  // to are not reported here.
  void gather_strings(std::vector<const DexString*>& lstring) const;

  void gather_types(std::vector<const DexType*>& ltype) const;

  void gather_init_classes(std::vector<const DexType*>& ltype) const;

  void gather_fields(std::vector<DexFieldRef*>& lfield) const;

  void gather_methods(std::vector<DexMethodRef*>& lmethod) const;

  void gather_callsites(std::vector<DexCallSite*>& lcallsite) const {
    if (has_callsite()) {
      lcallsite.push_back(m_callsite);
    }
  }

  void gather_methodhandles(std::vector<DexMethodHandle*>& lmethodhandle) const;

  void gather_protos(std::vector<DexProto*>& lproto) const {
    if (has_proto()) {
      lproto.push_back(m_proto);
    } else if (has_signature_polymorphic()) {
      lproto.push_back(get_callsite_proto());
    }
  }

  // Compute current instruction's hash.
  uint64_t hash() const;

 private:
  std::string show_opcode() const; // To avoid "Show.h" in the header.

  // 4 is chosen as it brings up the size of IRInstruction to 32 bytes (on a 64
  // bit system). We could bring it down to 24 with a maximum value of 2, but
  // jemalloc puts both 24-bytes and 32-byte objects into the same bucket. In
  // practice, most IRInstructions have 2 or fewer source registers, so we can
  // avoid a vector allocation most of the time.
  static constexpr uint8_t MAX_NUM_INLINE_SRCS = 4;

  // The fields of IRInstruction are carefully selected and ordered to avoid
  // empty packing bytes and minimize total size. This is optimized for 8 byte
  // alignment on a 64bit system.

  IROpcode m_opcode; // 2 bytes
  // If m_num_srcs > MAX_NUM_INLINE_SRCS, then the registers reside in an
  // out-of-line m_srcs array which is appropriately sized.
  src_index_t m_num_srcs{0}; // 2 bytes
  reg_t m_dest{0}; // 4 bytes
  // 8 bytes so far
  union {
    // Zero-initialize this union with the uint64_t member instead of a
    // pointer-type member so that it works properly even on 32-bit machines
    uint64_t m_literal{0};
    const DexString* m_string;
    const DexType* m_type;
    DexFieldRef* m_field;
    DexMethodRef* m_method;
    DexOpcodeData* m_data;
    DexCallSite* m_callsite;
    DexMethodHandle* m_methodhandle;
    DexProto* m_proto;
    DexSignaturePolymorphicRef* m_signature_polymorphic;
  };
  // 16 bytes so far
  union {
    // m_inline_srcs is used when m_num_srcs <= MAX_NUM_INLINE_SRCS
    reg_t m_inline_srcs[MAX_NUM_INLINE_SRCS] = {0};
    // m_srcs points to an array of srcs when m_num_srcs > MAX_NUM_INLINE_SRCS
    // Be careful to malloc and free it correctly!
    reg_t* m_srcs;
  };
  // 32 bytes total
};

/*
 * The number of bits required to encode the given value. I.e. the offset of
 * the most significant bit.
 */
bit_width_t required_bit_width(uint16_t v);

/*
 * A `check-cast` of the object in `src_dest` to `type`, followed by the
 * `move-result-pseudo-object` that puts the result back in `src_dest`.
 */
std::vector<IRInstruction*> make_check_cast(const DexType* type,
                                            reg_t src_dest);

/*
 * Whether instruction must be converted to /range form in order to encode it
 * as a DexInstruction
 */
bool needs_range_conversion(const IRInstruction*);
