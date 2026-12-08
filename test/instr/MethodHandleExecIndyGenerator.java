/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.facebook.redex.test.instr;

import static org.objectweb.asm.Opcodes.*;

import java.io.FileOutputStream;
import java.io.IOException;
import java.util.jar.JarEntry;
import java.util.jar.JarOutputStream;
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Label;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Type;

/**
 * Writes a jar with the class MethodHandleExecIndy, whose invokedynamic instructions with an app
 * bootstrap method and ldc of method handles and method types Java source cannot express. d8 turns
 * them into invoke-custom, const-method-handle and const-method-type.
 *
 * <p>Usage: MethodHandleExecIndyGenerator OUTPUT_JAR
 */
public class MethodHandleExecIndyGenerator {
  private static final String PACKAGE = "com/facebook/redex/test/instr/";
  private static final String INDY = PACKAGE + "MethodHandleExecIndy";
  private static final String TARGET = PACKAGE + "MethodHandleExecTarget";
  private static final String MH = "java/lang/invoke/MethodHandle";
  private static final String BSM_DESC =
      "(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;"
          + "Ljava/lang/invoke/MethodHandle;Ljava/lang/invoke/MethodType;Ljava/lang/String;I)"
          + "Ljava/lang/invoke/CallSite;";

  public static void main(String[] args) throws IOException {
    try (JarOutputStream jar = new JarOutputStream(new FileOutputStream(args[0]))) {
      JarEntry entry = new JarEntry(INDY + ".class");
      // A fixed time keeps the jar identical across builds.
      entry.setTime(0);
      jar.putNextEntry(entry);
      jar.write(generate());
      jar.closeEntry();
    }
  }

  private static byte[] generate() {
    ClassWriter cw = new ClassWriter(ClassWriter.COMPUTE_FRAMES | ClassWriter.COMPUTE_MAXS);
    cw.visit(V1_8, ACC_PUBLIC | ACC_SUPER, INDY, null, "java/lang/Object", null);

    MethodVisitor mv = cw.visitMethod(ACC_PUBLIC, "<init>", "()V", null, null);
    mv.visitCode();
    mv.visitVarInsn(ALOAD, 0);
    mv.visitMethodInsn(INVOKESPECIAL, "java/lang/Object", "<init>", "()V", false);
    mv.visitInsn(RETURN);
    mv.visitMaxs(0, 0);
    mv.visitEnd();

    Handle bsm = new Handle(H_INVOKESTATIC, TARGET, "bsm", BSM_DESC, false);
    Handle add = new Handle(H_INVOKESTATIC, TARGET, "add", "(II)I", false);
    Handle concat =
        new Handle(
            H_INVOKESTATIC, TARGET, "concat", "(Ljava/lang/String;I)Ljava/lang/String;", false);
    Handle virt = new Handle(H_INVOKEVIRTUAL, TARGET, "virt", "(I)I", false);

    // static int callAdd(int a, int b): invoke-custom
    mv = cw.visitMethod(ACC_PUBLIC | ACC_STATIC, "callAdd", "(II)I", null, null);
    mv.visitCode();
    mv.visitVarInsn(ILOAD, 0);
    mv.visitVarInsn(ILOAD, 1);
    mv.visitInvokeDynamicInsn("add", "(II)I", bsm, add, Type.getMethodType("(II)I"), "tag", 1);
    mv.visitInsn(IRETURN);
    mv.visitMaxs(0, 0);
    mv.visitEnd();

    // static int callAdd2(int a, int b): the same invoke-custom in another method
    mv = cw.visitMethod(ACC_PUBLIC | ACC_STATIC, "callAdd2", "(II)I", null, null);
    mv.visitCode();
    mv.visitVarInsn(ILOAD, 0);
    mv.visitVarInsn(ILOAD, 1);
    mv.visitInvokeDynamicInsn("add", "(II)I", bsm, add, Type.getMethodType("(II)I"), "tag", 1);
    mv.visitInsn(IRETURN);
    mv.visitMaxs(0, 0);
    mv.visitEnd();

    // static String callConcat(String s, int k): invoke-custom
    mv =
        cw.visitMethod(
            ACC_PUBLIC | ACC_STATIC,
            "callConcat",
            "(Ljava/lang/String;I)Ljava/lang/String;",
            null,
            null);
    mv.visitCode();
    mv.visitVarInsn(ALOAD, 0);
    mv.visitVarInsn(ILOAD, 1);
    mv.visitInvokeDynamicInsn(
        "concat",
        "(Ljava/lang/String;I)Ljava/lang/String;",
        bsm,
        concat,
        Type.getMethodType("(Ljava/lang/String;I)Ljava/lang/String;"),
        "concat",
        100);
    mv.visitInsn(ARETURN);
    mv.visitMaxs(0, 0);
    mv.visitEnd();

    // static Object constHandle() { return (int) MethodHandle(add).invokeExact(40, 2); }:
    // const-method-handle, then invoke-polymorphic
    mv = cw.visitMethod(ACC_PUBLIC | ACC_STATIC, "constHandle", "()Ljava/lang/Object;", null, null);
    mv.visitCode();
    mv.visitLdcInsn(add);
    mv.visitIntInsn(BIPUSH, 40);
    mv.visitInsn(ICONST_2);
    mv.visitMethodInsn(INVOKEVIRTUAL, MH, "invokeExact", "(II)I", false);
    mv.visitMethodInsn(
        INVOKESTATIC, "java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;", false);
    mv.visitInsn(ARETURN);
    mv.visitMaxs(0, 0);
    mv.visitEnd();

    // static Object constType() { return MethodType((String, long) -> int[]); }:
    // const-method-type
    mv = cw.visitMethod(ACC_PUBLIC | ACC_STATIC, "constType", "()Ljava/lang/Object;", null, null);
    mv.visitCode();
    mv.visitLdcInsn(Type.getMethodType("(Ljava/lang/String;J)[I"));
    mv.visitInsn(ARETURN);
    mv.visitMaxs(0, 0);
    mv.visitEnd();

    // static Object constVirtualHandle(MethodHandleExecTarget t) {
    //   return (int) MethodHandle(MethodHandleExecTarget.virt).invokeExact(t, 3);
    // }: const-method-handle of kind invoke-instance
    mv =
        cw.visitMethod(
            ACC_PUBLIC | ACC_STATIC,
            "constVirtualHandle",
            "(L" + TARGET + ";)Ljava/lang/Object;",
            null,
            null);
    mv.visitCode();
    mv.visitLdcInsn(virt);
    mv.visitVarInsn(ALOAD, 0);
    mv.visitInsn(ICONST_3);
    mv.visitMethodInsn(INVOKEVIRTUAL, MH, "invokeExact", "(L" + TARGET + ";I)I", false);
    mv.visitMethodInsn(
        INVOKESTATIC, "java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;", false);
    mv.visitInsn(ARETURN);
    mv.visitMaxs(0, 0);
    mv.visitEnd();

    // static boolean constantsAreDistinct() {
    //   return MethodType((String, long) -> int[]) != MethodType((int, int) -> int)
    //       && MethodHandle(add) != MethodHandle(concat);
    // }: two const-method-type and two const-method-handle in one method
    mv = cw.visitMethod(ACC_PUBLIC | ACC_STATIC, "constantsAreDistinct", "()Z", null, null);
    mv.visitCode();
    Label same = new Label();
    mv.visitLdcInsn(Type.getMethodType("(Ljava/lang/String;J)[I"));
    mv.visitLdcInsn(Type.getMethodType("(II)I"));
    mv.visitJumpInsn(IF_ACMPEQ, same);
    mv.visitLdcInsn(add);
    mv.visitLdcInsn(concat);
    mv.visitJumpInsn(IF_ACMPEQ, same);
    mv.visitInsn(ICONST_1);
    mv.visitInsn(IRETURN);
    mv.visitLabel(same);
    mv.visitInsn(ICONST_0);
    mv.visitInsn(IRETURN);
    mv.visitMaxs(0, 0);
    mv.visitEnd();

    cw.visitEnd();
    return cw.toByteArray();
  }
}
