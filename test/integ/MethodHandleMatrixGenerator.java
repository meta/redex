/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redextest;

import static com.android.tools.smali.dexlib2.Opcode.ADD_INT;
import static com.android.tools.smali.dexlib2.Opcode.CONST;
import static com.android.tools.smali.dexlib2.Opcode.CONST_METHOD_HANDLE;
import static com.android.tools.smali.dexlib2.Opcode.CONST_METHOD_TYPE;
import static com.android.tools.smali.dexlib2.Opcode.CONST_WIDE;
import static com.android.tools.smali.dexlib2.Opcode.DOUBLE_TO_INT;
import static com.android.tools.smali.dexlib2.Opcode.IF_NE;
import static com.android.tools.smali.dexlib2.Opcode.IGET;
import static com.android.tools.smali.dexlib2.Opcode.INVOKE_CUSTOM;
import static com.android.tools.smali.dexlib2.Opcode.INVOKE_CUSTOM_RANGE;
import static com.android.tools.smali.dexlib2.Opcode.INVOKE_DIRECT;
import static com.android.tools.smali.dexlib2.Opcode.INVOKE_POLYMORPHIC;
import static com.android.tools.smali.dexlib2.Opcode.INVOKE_POLYMORPHIC_RANGE;
import static com.android.tools.smali.dexlib2.Opcode.INVOKE_VIRTUAL;
import static com.android.tools.smali.dexlib2.Opcode.IPUT;
import static com.android.tools.smali.dexlib2.Opcode.LONG_TO_INT;
import static com.android.tools.smali.dexlib2.Opcode.MOVE_OBJECT_FROM16;
import static com.android.tools.smali.dexlib2.Opcode.MOVE_RESULT;
import static com.android.tools.smali.dexlib2.Opcode.MOVE_RESULT_OBJECT;
import static com.android.tools.smali.dexlib2.Opcode.NEW_INSTANCE;
import static com.android.tools.smali.dexlib2.Opcode.RETURN;
import static com.android.tools.smali.dexlib2.Opcode.RETURN_OBJECT;
import static com.android.tools.smali.dexlib2.Opcode.RETURN_VOID;
import static com.android.tools.smali.dexlib2.Opcode.SGET;
import static com.android.tools.smali.dexlib2.Opcode.SGET_OBJECT;

import com.android.tools.smali.dexlib2.AccessFlags;
import com.android.tools.smali.dexlib2.DexFileFactory;
import com.android.tools.smali.dexlib2.MethodHandleType;
import com.android.tools.smali.dexlib2.Opcode;
import com.android.tools.smali.dexlib2.Opcodes;
import com.android.tools.smali.dexlib2.ValueType;
import com.android.tools.smali.dexlib2.builder.MethodImplementationBuilder;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction10x;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction11x;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction12x;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction21c;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction22c;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction22t;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction22x;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction23x;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction31i;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction35c;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction3rc;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction45cc;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction4rcc;
import com.android.tools.smali.dexlib2.builder.instruction.BuilderInstruction51l;
import com.android.tools.smali.dexlib2.iface.ClassDef;
import com.android.tools.smali.dexlib2.iface.DexFile;
import com.android.tools.smali.dexlib2.iface.Method;
import com.android.tools.smali.dexlib2.iface.MethodImplementation;
import com.android.tools.smali.dexlib2.iface.instruction.DualReferenceInstruction;
import com.android.tools.smali.dexlib2.iface.instruction.Instruction;
import com.android.tools.smali.dexlib2.iface.instruction.ReferenceInstruction;
import com.android.tools.smali.dexlib2.iface.reference.CallSiteReference;
import com.android.tools.smali.dexlib2.iface.reference.FieldReference;
import com.android.tools.smali.dexlib2.iface.reference.MethodHandleReference;
import com.android.tools.smali.dexlib2.iface.reference.MethodProtoReference;
import com.android.tools.smali.dexlib2.iface.reference.MethodReference;
import com.android.tools.smali.dexlib2.iface.reference.Reference;
import com.android.tools.smali.dexlib2.iface.value.DoubleEncodedValue;
import com.android.tools.smali.dexlib2.iface.value.EncodedValue;
import com.android.tools.smali.dexlib2.iface.value.IntEncodedValue;
import com.android.tools.smali.dexlib2.iface.value.LongEncodedValue;
import com.android.tools.smali.dexlib2.iface.value.MethodHandleEncodedValue;
import com.android.tools.smali.dexlib2.iface.value.MethodTypeEncodedValue;
import com.android.tools.smali.dexlib2.iface.value.StringEncodedValue;
import com.android.tools.smali.dexlib2.iface.value.TypeEncodedValue;
import com.android.tools.smali.dexlib2.immutable.ImmutableClassDef;
import com.android.tools.smali.dexlib2.immutable.ImmutableDexFile;
import com.android.tools.smali.dexlib2.immutable.ImmutableField;
import com.android.tools.smali.dexlib2.immutable.ImmutableMethod;
import com.android.tools.smali.dexlib2.immutable.ImmutableMethodParameter;
import com.android.tools.smali.dexlib2.immutable.reference.ImmutableCallSiteReference;
import com.android.tools.smali.dexlib2.immutable.reference.ImmutableFieldReference;
import com.android.tools.smali.dexlib2.immutable.reference.ImmutableMethodHandleReference;
import com.android.tools.smali.dexlib2.immutable.reference.ImmutableMethodProtoReference;
import com.android.tools.smali.dexlib2.immutable.reference.ImmutableMethodReference;
import com.android.tools.smali.dexlib2.immutable.reference.ImmutableTypeReference;
import com.android.tools.smali.dexlib2.immutable.value.ImmutableDoubleEncodedValue;
import com.android.tools.smali.dexlib2.immutable.value.ImmutableIntEncodedValue;
import com.android.tools.smali.dexlib2.immutable.value.ImmutableLongEncodedValue;
import com.android.tools.smali.dexlib2.immutable.value.ImmutableMethodHandleEncodedValue;
import com.android.tools.smali.dexlib2.immutable.value.ImmutableMethodTypeEncodedValue;
import com.android.tools.smali.dexlib2.immutable.value.ImmutableStringEncodedValue;
import com.android.tools.smali.dexlib2.immutable.value.ImmutableTypeEncodedValue;
import com.android.tools.smali.dexlib2.writer.pool.DexPool;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;

/**
 * Generates the dex 038/039 method handle matrix that `MethodHandleMatrixTest.cpp` and
 * `MethodHandleMatrixPassManagerTest.cpp` read, independently of Redex. For each dex version,
 * method handle kind, call encoding (fixed or range) and bootstrap argument layout it writes one
 * dex file, `<case>.dex`, and `<case>.expected`: the dynamic-invoke operands of every method as
 * dexlib2 reads them back from that file, one sorted line each, in the format
 * `MethodHandleMatrixTestHelper.h` prints Redex's view in.
 *
 * <p>Each file holds a runnable program, roughly:
 *
 * <pre>
 *   class Main implements Face {
 *     static int s = SEED + 7;
 *     int x;
 *     static CallSite bootstrap(Lookup lookup, String name, MethodType type,
 *                               MethodHandle target, int seed, ...layout) {
 *       return seed == SEED ? new ConstantCallSite(target) : null;
 *     }
 *     public static void main(String[] args) {
 *       // invoke-custom whose bootstrap arguments hold a method handle of the
 *       // case's kind, which the call site then calls.
 *       print(kindCall(...));
 *       // invoke-custom with long and double arguments: five argument words,
 *       // six in the range case.
 *       print(wideCall(1L << 32 + SEED, 27.75, 31[, 41]));
 *       // dex 039 only.
 *       print((int) MethodHandle(simple).invokeExact(arg)
 *             + MethodType((I)I).parameterCount());
 *     }
 *   }
 * </pre>
 */
public final class MethodHandleMatrixGenerator {
  private static final String MAIN = "Lfixture/Main;";
  private static final String FACE = "Lfixture/Face;";
  private static final String OBJECT = "Ljava/lang/Object;";
  private static final String STRING = "Ljava/lang/String;";
  private static final String CLASS = "Ljava/lang/Class;";
  private static final String METHOD_HANDLE = "Ljava/lang/invoke/MethodHandle;";
  private static final String METHOD_TYPE = "Ljava/lang/invoke/MethodType;";
  private static final String LOOKUP = "Ljava/lang/invoke/MethodHandles$Lookup;";
  private static final String CALL_SITE = "Ljava/lang/invoke/CallSite;";
  private static final String CONSTANT_CALL_SITE = "Ljava/lang/invoke/ConstantCallSite;";
  private static final String PRINT_STREAM = "Ljava/io/PrintStream;";

  private static final int[] VERSIONS = {38, 39};
  // Indexed by the method handle type, which is the same in dexlib2 and in the
  // dex format.
  private static final String[] KIND_NAMES = {
    "static_put",
    "static_get",
    "instance_put",
    "instance_get",
    "invoke_static",
    "invoke_instance",
    "invoke_constructor",
    "invoke_direct",
    "invoke_interface",
  };
  // Extra bootstrap arguments after the method handle and the int seed: none;
  // a long, a double and a string; a class, a method type and a string.
  private static final String[] LAYOUT_NAMES = {"plain", "wide", "constants"};

  private static final ImmutableFieldReference STATIC_FIELD = field(MAIN, "s", "I");
  private static final ImmutableFieldReference INSTANCE_FIELD = field(MAIN, "x", "I");
  private static final ImmutableMethodReference CONSTRUCTOR = method(MAIN, "<init>", "V", "I");
  private static final ImmutableMethodReference SIMPLE = method(MAIN, "simple", "I", "I");

  private MethodHandleMatrixGenerator() {}

  public static void main(String[] args) throws IOException {
    if (args.length != 1) {
      throw new IllegalArgumentException("usage: MethodHandleMatrixGenerator <output directory>");
    }
    Path out = Paths.get(args[0]);
    Files.createDirectories(out);
    for (int version : VERSIONS) {
      for (int kind = 0; kind < KIND_NAMES.length; kind++) {
        for (boolean range : new boolean[] {false, true}) {
          for (int layout = 0; layout < LAYOUT_NAMES.length; layout++) {
            generate(out, version, kind, range, layout);
          }
        }
      }
    }
  }

  private static void generate(Path out, int version, int kind, boolean range, int layout)
      throws IOException {
    String name =
        "dex0"
            + version
            + "_"
            + KIND_NAMES[kind]
            + (range ? "_range_" : "_fixed_")
            + LAYOUT_NAMES[layout];
    // Distinct per case, so that a value from the wrong call site or case
    // shows.
    int seed = version * 100 + kind * 10 + layout * 2 + (range ? 1 : 0);
    Path dex = out.resolve(name + ".dex");
    DexPool.writeTo(
        dex.toString(),
        new ImmutableDexFile(
            Opcodes.forDexVersion(version),
            Arrays.asList(mainClass(version, kind, range, layout, seed), faceInterface())));
    Files.write(
        out.resolve(name + ".expected"),
        describe(dex, version),
        StandardCharsets.US_ASCII);
  }

  private static ImmutableClassDef mainClass(
      int version, int kind, boolean range, int layout, int seed) {
    List<ImmutableMethod> methods = new ArrayList<>();

    Code code = new Code(2);
    code.invoke(INVOKE_DIRECT, method(OBJECT, "<init>", "V"), 0);
    code.fieldAccess(IPUT, 1, 0, INSTANCE_FIELD);
    code.op(RETURN_VOID);
    methods.add(
        concrete(CONSTRUCTOR, AccessFlags.PUBLIC.getValue() | AccessFlags.CONSTRUCTOR.getValue(), code));

    code = new Code(2);
    code.constant(0, seed + 1);
    code.binary(ADD_INT, 0, 0, 1);
    code.one(RETURN, 0);
    methods.add(concrete(SIMPLE, AccessFlags.PUBLIC.getValue() | AccessFlags.STATIC.getValue(), code));

    for (String target : new String[] {"virtualValue", "directValue", "interfaceValue"}) {
      code = new Code(3);
      code.fieldAccess(IGET, 0, 1, INSTANCE_FIELD);
      code.binary(ADD_INT, 0, 0, 2);
      code.one(RETURN, 0);
      int access =
          target.equals("directValue") ? AccessFlags.PRIVATE.getValue() : AccessFlags.PUBLIC.getValue();
      methods.add(concrete(method(MAIN, target, "I", "I"), access, code));
    }

    // What the method handle of the case's kind refers to, and the method type
    // of the call site that calls it.
    Reference target;
    String[] dynamicArgs;
    String dynamicResult;
    switch (kind) {
      case MethodHandleType.STATIC_PUT:
        target = STATIC_FIELD;
        dynamicArgs = new String[] {"I"};
        dynamicResult = "V";
        break;
      case MethodHandleType.STATIC_GET:
        target = STATIC_FIELD;
        dynamicArgs = new String[] {};
        dynamicResult = "I";
        break;
      case MethodHandleType.INSTANCE_PUT:
        target = INSTANCE_FIELD;
        dynamicArgs = new String[] {MAIN, "I"};
        dynamicResult = "V";
        break;
      case MethodHandleType.INSTANCE_GET:
        target = INSTANCE_FIELD;
        dynamicArgs = new String[] {MAIN};
        dynamicResult = "I";
        break;
      case MethodHandleType.INVOKE_STATIC:
        target = SIMPLE;
        dynamicArgs = new String[] {"I"};
        dynamicResult = "I";
        break;
      case MethodHandleType.INVOKE_INSTANCE:
        target = method(MAIN, "virtualValue", "I", "I");
        dynamicArgs = new String[] {MAIN, "I"};
        dynamicResult = "I";
        break;
      case MethodHandleType.INVOKE_CONSTRUCTOR:
        target = CONSTRUCTOR;
        dynamicArgs = new String[] {"I"};
        dynamicResult = MAIN;
        break;
      case MethodHandleType.INVOKE_DIRECT:
        target = method(MAIN, "directValue", "I", "I");
        dynamicArgs = new String[] {MAIN, "I"};
        dynamicResult = "I";
        break;
      case MethodHandleType.INVOKE_INTERFACE:
        target = method(FACE, "interfaceValue", "I", "I");
        dynamicArgs = new String[] {FACE, "I"};
        dynamicResult = "I";
        break;
      default:
        throw new IllegalArgumentException("method handle kind " + kind);
    }
    ImmutableMethodProtoReference dynamicProto = proto(dynamicResult, dynamicArgs);

    List<String> bootstrapArgs =
        new ArrayList<>(Arrays.asList(LOOKUP, STRING, METHOD_TYPE, METHOD_HANDLE, "I"));
    int layoutWords = 0;
    if (layout == 1) {
      bootstrapArgs.addAll(Arrays.asList("J", "D", STRING));
      layoutWords = 5;
    } else if (layout == 2) {
      bootstrapArgs.addAll(Arrays.asList(CLASS, METHOD_TYPE, STRING));
      layoutWords = 3;
    }
    ImmutableMethodReference bootstrap =
        method(MAIN, "bootstrap", CALL_SITE, bootstrapArgs.toArray(new String[0]));
    // The bootstrap checks the int argument; a wrong one links no call site,
    // which fails at run time.
    code = new Code(7 + layoutWords);
    code.constant(0, seed);
    code.impl.addInstruction(new BuilderInstruction22t(IF_NE, 0, 6, code.impl.getLabel("bad")));
    code.ref(NEW_INSTANCE, 0, new ImmutableTypeReference(CONSTANT_CALL_SITE));
    code.invoke(INVOKE_DIRECT, method(CONSTANT_CALL_SITE, "<init>", "V", METHOD_HANDLE), 0, 5);
    code.one(RETURN_OBJECT, 0);
    code.impl.addLabel("bad");
    code.constant(0, 0);
    code.one(RETURN_OBJECT, 0);
    methods.add(
        concrete(bootstrap, AccessFlags.PUBLIC.getValue() | AccessFlags.STATIC.getValue(), code));

    String[] wideArgs = range ? new String[] {"J", "D", "I", "I"} : new String[] {"J", "D", "I"};
    ImmutableMethodReference wide = method(MAIN, "wide", "I", wideArgs);
    code = new Code(range ? 8 : 7);
    code.two(LONG_TO_INT, 0, 2);
    code.two(DOUBLE_TO_INT, 1, 4);
    code.binary(ADD_INT, 0, 0, 1);
    code.binary(ADD_INT, 0, 0, 6);
    if (range) {
      code.binary(ADD_INT, 0, 0, 7);
    }
    code.one(RETURN, 0);
    methods.add(concrete(wide, AccessFlags.PUBLIC.getValue() | AccessFlags.STATIC.getValue(), code));

    // Fixed calls take their arguments from v3 up, range calls from v20 up;
    // v3 also holds the receiver object, because field access and fixed calls
    // need registers below 16.
    code = new Code(31);
    int first = range ? 20 : 3;
    int object = 3;
    boolean hasReceiver =
        dynamicArgs.length > 0 && (dynamicArgs[0].equals(MAIN) || dynamicArgs[0].equals(FACE));
    int arg = seed + 11;
    if (hasReceiver) {
      code.ref(NEW_INSTANCE, object, new ImmutableTypeReference(MAIN));
      code.constant(object + 1, seed + 13);
      code.invoke(INVOKE_DIRECT, CONSTRUCTOR, object, object + 1);
      if (range) {
        code.impl.addInstruction(new BuilderInstruction22x(MOVE_OBJECT_FROM16, first, object));
      }
    }
    if (dynamicArgs.length > (hasReceiver ? 1 : 0)) {
      code.constant(first + (hasReceiver ? 1 : 0), arg);
    }
    code.invokeCustom(
        range,
        callSite("kindCall", bootstrap, handle(kind, target), dynamicProto, seed, layout),
        first,
        dynamicArgs.length);
    if (dynamicResult.equals("I")) {
      code.one(MOVE_RESULT, 1);
    } else if (dynamicResult.equals(MAIN)) {
      code.one(MOVE_RESULT_OBJECT, object);
      code.fieldAccess(IGET, 1, object, INSTANCE_FIELD);
    } else if (kind == MethodHandleType.STATIC_PUT) {
      code.ref(SGET, 1, STATIC_FIELD);
    } else {
      code.fieldAccess(IGET, 1, object, INSTANCE_FIELD);
    }
    code.print(1);

    code.wide(first, (1L << 32) + seed);
    code.wide(first + 2, Double.doubleToRawLongBits(27.75));
    code.constant(first + 4, 31);
    if (range) {
      code.constant(first + 5, 41);
    }
    code.invokeCustom(
        range,
        callSite(
            "wideCall",
            bootstrap,
            handle(MethodHandleType.INVOKE_STATIC, wide),
            proto("I", wideArgs),
            seed,
            layout),
        first,
        range ? 6 : 5);
    code.one(MOVE_RESULT, 1);
    code.print(1);

    if (version >= 39) {
      code.ref(CONST_METHOD_HANDLE, first, handle(MethodHandleType.INVOKE_STATIC, SIMPLE));
      code.constant(first + 1, arg);
      code.invokePolymorphic(range, first, proto("I", "I"));
      code.one(MOVE_RESULT, 1);
      code.ref(CONST_METHOD_TYPE, 2, proto("I", "I"));
      code.invoke(INVOKE_VIRTUAL, method(METHOD_TYPE, "parameterCount", "I"), 2);
      code.one(MOVE_RESULT, 2);
      code.binary(ADD_INT, 1, 1, 2);
      code.print(1);
    }
    code.op(RETURN_VOID);
    methods.add(
        concrete(
            method(MAIN, "main", "V", "[Ljava/lang/String;"),
            AccessFlags.PUBLIC.getValue() | AccessFlags.STATIC.getValue(),
            code));

    List<ImmutableField> fields =
        Arrays.asList(
            new ImmutableField(
                MAIN,
                "s",
                "I",
                AccessFlags.PUBLIC.getValue() | AccessFlags.STATIC.getValue(),
                new ImmutableIntEncodedValue(seed + 7),
                null,
                Collections.emptySet()),
            new ImmutableField(
                MAIN, "x", "I", AccessFlags.PUBLIC.getValue(), null, null, Collections.emptySet()));
    return new ImmutableClassDef(
        MAIN,
        AccessFlags.PUBLIC.getValue(),
        OBJECT,
        Collections.singletonList(FACE),
        "Main.java",
        null,
        fields,
        methods);
  }

  private static ImmutableClassDef faceInterface() {
    return new ImmutableClassDef(
        FACE,
        AccessFlags.PUBLIC.getValue()
            | AccessFlags.INTERFACE.getValue()
            | AccessFlags.ABSTRACT.getValue(),
        OBJECT,
        null,
        "Face.java",
        null,
        null,
        Collections.singletonList(
            concrete(
                method(FACE, "interfaceValue", "I", "I"),
                AccessFlags.PUBLIC.getValue() | AccessFlags.ABSTRACT.getValue(),
                null)));
  }

  private static ImmutableCallSiteReference callSite(
      String name,
      ImmutableMethodReference bootstrap,
      ImmutableMethodHandleReference target,
      ImmutableMethodProtoReference proto,
      int seed,
      int layout) {
    List<EncodedValue> args = new ArrayList<>();
    args.add(new ImmutableMethodHandleEncodedValue(target));
    args.add(new ImmutableIntEncodedValue(seed));
    if (layout == 1) {
      args.add(new ImmutableLongEncodedValue(-0x123456789L - seed));
      args.add(new ImmutableDoubleEncodedValue(seed + 0.125));
    } else if (layout == 2) {
      args.add(new ImmutableTypeEncodedValue(MAIN));
      args.add(new ImmutableMethodTypeEncodedValue(proto));
    }
    if (layout != 0) {
      args.add(new ImmutableStringEncodedValue("payload-" + seed));
    }
    return new ImmutableCallSiteReference(
        name, handle(MethodHandleType.INVOKE_STATIC, bootstrap), name, proto, args);
  }

  /**
   * The dynamic-invoke operands of every method of the dex file at `path`, one line per
   * instruction, sorted. Fixed and range forms print the same.
   */
  private static List<String> describe(Path path, int version) throws IOException {
    DexFile dex = DexFileFactory.loadDexFile(path.toFile(), Opcodes.forDexVersion(version));
    List<String> lines = new ArrayList<>();
    for (ClassDef cls : dex.getClasses()) {
      for (Method method : cls.getMethods()) {
        MethodImplementation impl = method.getImplementation();
        if (impl == null) {
          continue;
        }
        for (Instruction insn : impl.getInstructions()) {
          String operands = describe(insn);
          if (operands != null) {
            lines.add(methodName(method) + " " + operands);
          }
        }
      }
    }
    Collections.sort(lines);
    return lines;
  }

  private static String describe(Instruction insn) {
    Opcode op = insn.getOpcode();
    if (op == INVOKE_CUSTOM || op == INVOKE_CUSTOM_RANGE) {
      CallSiteReference site = (CallSiteReference) ((ReferenceInstruction) insn).getReference();
      List<String> args = new ArrayList<>();
      for (EncodedValue value : site.getExtraArguments()) {
        args.add(value(value));
      }
      return "invoke-custom bootstrap="
          + handle(site.getMethodHandle())
          + " name="
          + site.getMethodName()
          + " type="
          + proto(site.getMethodProto())
          + " args=["
          + String.join(", ", args)
          + "]";
    }
    if (op == INVOKE_POLYMORPHIC || op == INVOKE_POLYMORPHIC_RANGE) {
      DualReferenceInstruction dual = (DualReferenceInstruction) insn;
      return "invoke-polymorphic "
          + methodName((MethodReference) dual.getReference())
          + " "
          + proto((MethodProtoReference) dual.getReference2());
    }
    if (op == CONST_METHOD_HANDLE) {
      return "const-method-handle "
          + handle((MethodHandleReference) ((ReferenceInstruction) insn).getReference());
    }
    if (op == CONST_METHOD_TYPE) {
      return "const-method-type "
          + proto((MethodProtoReference) ((ReferenceInstruction) insn).getReference());
    }
    return null;
  }

  private static String value(EncodedValue value) {
    switch (value.getValueType()) {
      case ValueType.INT:
        return "int:" + ((IntEncodedValue) value).getValue();
      case ValueType.LONG:
        return "long:" + ((LongEncodedValue) value).getValue();
      case ValueType.DOUBLE:
        return "double:0x"
            + Long.toHexString(Double.doubleToRawLongBits(((DoubleEncodedValue) value).getValue()));
      case ValueType.STRING:
        return "string:" + ((StringEncodedValue) value).getValue();
      case ValueType.TYPE:
        return "type:" + ((TypeEncodedValue) value).getValue();
      case ValueType.METHOD_TYPE:
        return "method-type:" + proto(((MethodTypeEncodedValue) value).getValue());
      case ValueType.METHOD_HANDLE:
        return "method-handle:" + handle(((MethodHandleEncodedValue) value).getValue());
      default:
        throw new IllegalArgumentException("unexpected encoded value " + value);
    }
  }

  private static String handle(MethodHandleReference handle) {
    Reference member = handle.getMemberReference();
    String target =
        member instanceof FieldReference
            ? fieldName((FieldReference) member)
            : methodName((MethodReference) member);
    return KIND_NAMES[handle.getMethodHandleType()] + ":" + target;
  }

  private static String fieldName(FieldReference field) {
    return field.getDefiningClass() + "." + field.getName() + ":" + field.getType();
  }

  private static String methodName(MethodReference method) {
    return method.getDefiningClass()
        + "."
        + method.getName()
        + ":"
        + proto(method.getParameterTypes(), method.getReturnType());
  }

  private static String proto(MethodProtoReference proto) {
    return proto(proto.getParameterTypes(), proto.getReturnType());
  }

  private static String proto(List<? extends CharSequence> params, String result) {
    StringBuilder text = new StringBuilder("(");
    for (CharSequence param : params) {
      text.append(param);
    }
    return text.append(")").append(result).toString();
  }

  private static ImmutableMethodReference method(
      String cls, String name, String result, String... params) {
    return new ImmutableMethodReference(cls, name, Arrays.asList(params), result);
  }

  private static ImmutableFieldReference field(String cls, String name, String type) {
    return new ImmutableFieldReference(cls, name, type);
  }

  private static ImmutableMethodProtoReference proto(String result, String... params) {
    return new ImmutableMethodProtoReference(Arrays.asList(params), result);
  }

  private static ImmutableMethodHandleReference handle(int kind, Reference member) {
    return new ImmutableMethodHandleReference(kind, member);
  }

  private static ImmutableMethod concrete(ImmutableMethodReference ref, int access, Code code) {
    List<ImmutableMethodParameter> params = new ArrayList<>();
    for (CharSequence param : ref.getParameterTypes()) {
      params.add(new ImmutableMethodParameter(param.toString(), null, null));
    }
    return new ImmutableMethod(
        ref.getDefiningClass(),
        ref.getName(),
        params,
        ref.getReturnType(),
        access,
        Collections.emptySet(),
        Collections.emptySet(),
        code == null ? null : code.impl.getMethodImplementation());
  }

  /** A method body under construction. */
  private static final class Code {
    final MethodImplementationBuilder impl;

    Code(int registers) {
      impl = new MethodImplementationBuilder(registers);
    }

    void op(Opcode op) {
      impl.addInstruction(new BuilderInstruction10x(op));
    }

    void one(Opcode op, int a) {
      impl.addInstruction(new BuilderInstruction11x(op, a));
    }

    void two(Opcode op, int a, int b) {
      impl.addInstruction(new BuilderInstruction12x(op, a, b));
    }

    void binary(Opcode op, int a, int b, int c) {
      impl.addInstruction(new BuilderInstruction23x(op, a, b, c));
    }

    void constant(int a, int value) {
      impl.addInstruction(new BuilderInstruction31i(CONST, a, value));
    }

    void wide(int a, long value) {
      impl.addInstruction(new BuilderInstruction51l(CONST_WIDE, a, value));
    }

    void ref(Opcode op, int a, Reference ref) {
      impl.addInstruction(new BuilderInstruction21c(op, a, ref));
    }

    void fieldAccess(Opcode op, int a, int b, Reference ref) {
      impl.addInstruction(new BuilderInstruction22c(op, a, b, ref));
    }

    void invoke(Opcode op, Reference ref, int... args) {
      int[] regs = Arrays.copyOf(args, 5);
      impl.addInstruction(
          new BuilderInstruction35c(
              op, args.length, regs[0], regs[1], regs[2], regs[3], regs[4], ref));
    }

    void invokeCustom(boolean range, Reference site, int first, int count) {
      if (range) {
        impl.addInstruction(new BuilderInstruction3rc(INVOKE_CUSTOM_RANGE, first, count, site));
        return;
      }
      int[] regs = new int[count];
      for (int i = 0; i < count; i++) {
        regs[i] = first + i;
      }
      invoke(INVOKE_CUSTOM, site, regs);
    }

    // Calls the method handle in `first` with the int in `first + 1`.
    void invokePolymorphic(boolean range, int first, ImmutableMethodProtoReference proto) {
      ImmutableMethodReference invokeExact =
          method(METHOD_HANDLE, "invokeExact", OBJECT, "[Ljava/lang/Object;");
      if (range) {
        impl.addInstruction(
            new BuilderInstruction4rcc(INVOKE_POLYMORPHIC_RANGE, first, 2, invokeExact, proto));
      } else {
        impl.addInstruction(
            new BuilderInstruction45cc(
                INVOKE_POLYMORPHIC, 2, first, first + 1, 0, 0, 0, invokeExact, proto));
      }
    }

    void print(int value) {
      ref(SGET_OBJECT, 0, field("Ljava/lang/System;", "out", PRINT_STREAM));
      invoke(INVOKE_VIRTUAL, method(PRINT_STREAM, "println", "V", "I"), 0, value);
    }
  }
}
