/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package redex;

import java.util.Random;
import javax.annotation.Nullable;
import org.junit.Test;
import static org.assertj.core.api.Assertions.assertThat;

// POSTCHECK-LABEL: class: redex.$EnumUtils
// POSTCHECK-NEXT: Access flags: (PUBLIC, FINAL)
// POSTCHECK-NEXT: Superclass: java.lang.Object
// POSTCHECK: (PRIVATE, STATIC, FINAL) $VALUES:java.lang.Integer[]
// POSTCHECK: (PUBLIC, STATIC, FINAL) f0:java.lang.Integer
// POSTCHECK: (PUBLIC, STATIC, FINAL) f1:java.lang.Integer
// POSTCHECK: (PUBLIC, STATIC, FINAL) f2:java.lang.Integer
// POSTCHECK: (PUBLIC, STATIC, FINAL) f3:java.lang.Integer
// POSTCHECK-NOT: (PUBLIC, STATIC, FINAL) f4:java.lang.Integer

// This enum class contains some user defined static methods and it's never
// being casted to other types. It will be transformed to a class with only
// static methods by OptimizeEnumsPass.
// CHECK-LABEL: class: redex.SCORE
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
enum SCORE {
  ONE(11, "UNO"),
  TWO(12, "DOS"),
  THREE(13, null);

  SCORE(int data, String str) {
    myOtherField = str;
    myField = data;
    scoreToWin = 101;
    constantString = "IDoNotChange";
  }

  static final SCORE DEFAULT = ONE;
  static final SCORE[] array = values();
  static int number = 0;

  // Primitive or String instance fields are (usually) safe.
  // POSTCHECK-DAG: method: direct redex.SCORE.redex$OE$get_myField:(java.lang.Integer)int
  int myField;
  // POSTCHECK-DAG: method: direct redex.SCORE.redex$OE$get_myOtherField:(java.lang.Integer)java.lang.String
  String myOtherField;
  int scoreToWin;
  String constantString;

  // POSTCHECK-DAG: method: direct redex.SCORE.increase$REDEX${{.*}}:(java.lang.Integer)java.lang.Integer
  public static @Nullable SCORE increase(@Nullable SCORE score) {
    if (score == null) {
      return null;
    }
    switch (score) {
    case ONE:
      return TWO;
    case TWO:
    case THREE:
      return THREE;
    }
    return null;
  }

  private SCORE instance_direct() { return this; }

  // Virtual methods are safe.
  // POSTCHECK-DAG: method: direct redex.SCORE.is_max$REDEX${{.*}}:(java.lang.Integer)boolean
  public boolean is_max() { return instance_direct() == THREE; }

  // POSTCHECK-DAG: method: direct redex.SCORE.toString$REDEX${{.*}}:(java.lang.Integer)java.lang.String
  public String toString() {
    return this.myOtherField;
  }

  // POSTCHECK-DAG: method: direct redex.SCORE.getString$REDEX${{.*}}:(java.lang.Integer)java.lang.String
  public String getString() {
    return this.myOtherField;
  }

  // POSTCHECK-DAG: method: direct redex.SCORE.cast_to_enum_array$REDEX${{.*}}:(java.lang.Integer)java.lang.Integer[]
  public SCORE[] cast_to_enum_array() {
    Object result = SCORE.values();
    return (SCORE[]) result;
  }
}

interface Intf {
  int make(SCORE score);
  int make(int i);
}

// Some usages of SCORE.
class A {
  // As parameter.
  // POSTCHECK: method: virtual redex.A.ha$REDEX${{.*}}:(java.lang.Integer)int
  public int ha(SCORE score) { return 1; }
}

abstract class B extends A implements Intf {
  // As return value.
  // POSTCHECK: method: virtual redex.B.haha$REDEX${{.*}}:()java.lang.Integer
  public SCORE haha() { return SCORE.THREE; }
  public int make(int i) { return i * 7; }
  int ha(int i) { return 11; }
}

// CHECK-LABEL: class: redex.C
class C extends B {
  static @Nullable SCORE s_score = SCORE.ONE;
  // PRECHECK: (STATIC) array:redex.SCORE[][]
  // POSTCHECK: (STATIC) array$REDEX${{.*}}:java.lang.Integer[][]
  static SCORE[][] array;
  @Nullable SCORE i_score = SCORE.ONE;

  public void set(SCORE score) { i_score = score; }
  public @Nullable SCORE get() { return i_score; }

  public int make(SCORE score) { return score.ordinal() * 5; }
}

// This enum class only contains several Enum objects.
// It will be optimized by OptimizeEnumsPass.
// PRECHECK: class: redex.PURE_SCORE
// PRECHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NOT: class redex.PURE_SCORE
enum PURE_SCORE {
  ONE,
  TWO,
  THREE,
  FOUR,
  FIVE;
}

/* Some enums that are unsafe to be transformed. */
// CHECK: class: redex.USED_IN_UNSAFE_CONSTRUCTOR
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum USED_IN_UNSAFE_CONSTRUCTOR {
  ONE;
}
class HasUnsafeConstructor {
  HasUnsafeConstructor(USED_IN_UNSAFE_CONSTRUCTOR[] e) {}
  HasUnsafeConstructor(Integer[] e) {}
}
// CHECK: class: redex.MODIFIES_INSTANCE_FIELD
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum MODIFIES_INSTANCE_FIELD {
  ONE(1234);
  int myField;
  MODIFIES_INSTANCE_FIELD(int data) {
    myField = data;
  }
  public void modify() {
    myField++;
  }
}
// CHECK: class: redex.CAST_WHEN_RETURN
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CAST_WHEN_RETURN {
  ONE;
  public static Enum[] method() {
    CAST_WHEN_RETURN[] array = new CAST_WHEN_RETURN[1];
    array[0] = ONE;
    return array;
  }
}
// CHECK: class: redex.CAST_THIS_POINTER
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CAST_THIS_POINTER {
  ONE;
  public static void cast_this_method() {
    EnumHelper.inlined_method(CAST_THIS_POINTER.ONE);
  }
}
// CHECK: class: redex.CAST_THIS_POINTER_2
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CAST_THIS_POINTER_2 {
  ONE;
  public String cast_this_method() {
    return super.toString();
  }
}
// CHECK: class: redex.CAST_PARAMETER
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CAST_PARAMETER {
  ONE;
  public static <E extends Enum<E>> void method_accepts_enum_arg(
      @Nullable Enum<E> o) {}
  public static void method() { method_accepts_enum_arg(ONE); }
}
// CHECK: class: redex.USED_AS_CLASS_OBJECT
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum USED_AS_CLASS_OBJECT {
  ONE;
  public static <T> void method(Class<T> c) {}
  public static void method() { method(USED_AS_CLASS_OBJECT.class); }
}
// CHECK: class: redex.USED_IN_INSTANCE_OF
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum USED_IN_INSTANCE_OF {
  ONE;
  public static void method(boolean b) {}
  public static void method() { method(ONE instanceof USED_IN_INSTANCE_OF); }
}
// CHECK: class: redex.INHERITED_METHOD_CALL
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum INHERITED_METHOD_CALL {
  ONE;
  static Class<?> declaringClass(INHERITED_METHOD_CALL e) {
    return e.getDeclaringClass();
  }
}
// CHECK: class: redex.ARRAY_CLONED_TO_OBJECT
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum ARRAY_CLONED_TO_OBJECT {
  ONE;
  // javac emits `[LARRAY_CLONED_TO_OBJECT;.clone()` with no cast back.
  static Object snapshot(ARRAY_CLONED_TO_OBJECT[] values) {
    return values.clone();
  }
}
interface Shape {
  int sides();
}

// Implementing an interface is safe while the enum is never used as one.
// CHECK: class: redex.POLYGON
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// PRECHECK-NEXT: Interfaces: (redex.Shape)
// POSTCHECK-NEXT: Superclass: java.lang.Object
// POSTCHECK-NEXT: Interfaces: ()
enum POLYGON implements Shape {
  TRIANGLE,
  SQUARE;
  @Override
  public int sides() {
    return this == TRIANGLE ? 3 : 4;
  }
}
// Kept: sidesOf receives CIRCLE as a Shape and calls it through
// invoke-interface.
// CHECK: class: redex.SHAPE_ARGUMENT
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum SHAPE_ARGUMENT implements Shape {
  CIRCLE;
  @Override
  public int sides() {
    return 0;
  }
  static int sidesOf(Shape s) { return s.sides(); }
}
// Kept: once boxed, s instanceof Shape would be false.
// CHECK: class: redex.SHAPE_INSTANCE_OF
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum SHAPE_INSTANCE_OF implements Shape {
  CIRCLE;
  @Override
  public int sides() {
    return 0;
  }
  static boolean isShape(SHAPE_INSTANCE_OF s) { return s instanceof Shape; }
}
interface ShapeDefaults {
  // Not a constant, so javac reads it as LABELED_SHAPE.DEFAULT_LABEL instead of
  // inlining it.
  Object DEFAULT_LABEL = new StringBuilder("shape").toString();
}
// An interface field read through the enum class would no longer resolve.
// CHECK: class: redex.LABELED_SHAPE
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum LABELED_SHAPE implements ShapeDefaults {
  CIRCLE;
  static Object label() { return LABELED_SHAPE.DEFAULT_LABEL; }
}
// Instance fields without a constant value per constant are kept in arrays
// indexed by ordinal; their values, including object identity, are unchanged.
// CHECK: class: redex.STORED_FIELDS
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
// POSTCHECK-DAG: (PRIVATE, STATIC, FINAL) redex$OE$boxed:java.lang.Integer[]
// POSTCHECK-DAG: (PRIVATE, STATIC, FINAL) redex$OE$strings:java.lang.String[][]
enum STORED_FIELDS {
  FIRST(1000, new String[] {"a", "b"}, 1.5f),
  SECOND(null, null, (float) Math.sqrt(2.0));

  static final Integer BOXED = FIRST.boxed;
  final @Nullable Integer boxed;
  final @Nullable String[] strings;
  final float computed;

  STORED_FIELDS(@Nullable Integer boxed, @Nullable String[] strings,
                float computed) {
    this.boxed = boxed;
    this.strings = strings;
    this.computed = computed;
  }
}
// A field of an abstract class type keeps each constant's object itself:
// `Double.valueOf` returns a new object, and reading the field gives that one.
// CHECK: class: redex.AMOUNT
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
// POSTCHECK-DAG: (PRIVATE, STATIC, FINAL) redex$OE$n:java.lang.Number[]
enum AMOUNT {
  ONE(Integer.valueOf(1)),
  HALF(Double.valueOf(0.5));

  static final Number HALF_NUMBER = HALF.n;
  final Number n;

  AMOUNT(Number n) { this.n = n; }
}
// An Object field may hold another enum's constant. Passing it as an Object
// keeps that enum; the enum holding the field is still boxed.
// CHECK: class: redex.STORED_OTHER_ENUM
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
// POSTCHECK-DAG: (PRIVATE, STATIC, FINAL) redex$OE$target:java.lang.Object[]
enum STORED_OTHER_ENUM {
  ONE(STORED_TARGET.TARGET);

  final Object target;

  STORED_OTHER_ENUM(Object target) { this.target = target; }
}
// A field holding the instance itself cannot be kept once the instance is gone.
// CHECK: class: redex.STORED_SELF
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum STORED_SELF {
  ONE;

  final STORED_SELF self;

  STORED_SELF() { this.self = this; }
}
// CHECK: class: redex.STORED_TARGET
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum STORED_TARGET { TARGET }
// A constructor that upcasts its parameter when it stores it keeps the enum of
// the stored constant; the enum holding the field is still boxed.
// CHECK: class: redex.STORED_UPCAST_IN_CTOR
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
enum STORED_UPCAST_IN_CTOR {
  ONE(STORED_UPCAST_TARGET.TARGET);

  final Object target;

  STORED_UPCAST_IN_CTOR(STORED_UPCAST_TARGET target) { this.target = target; }
}
// CHECK: class: redex.STORED_UPCAST_TARGET
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum STORED_UPCAST_TARGET { TARGET }
// A field declared as another enum keeps that enum's constants; once both
// enums are boxed, its array is an Integer[] of boxed ordinals.
// CHECK: class: redex.STORED_BOXED_ENUM
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
// POSTCHECK-DAG: (PRIVATE, STATIC, FINAL) redex$OE$t{{.*}}:java.lang.Integer[]
enum STORED_BOXED_ENUM {
  ONE(STORED_BOXED_TARGET.Y);

  final STORED_BOXED_TARGET t;

  STORED_BOXED_ENUM(STORED_BOXED_TARGET t) { this.t = t; }
}
// CHECK: class: redex.STORED_BOXED_TARGET
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
enum STORED_BOXED_TARGET { X, Y }
// Primitive and String instance fields without a constant value per constant
// are kept in arrays indexed by ordinal.
// CHECK: class: redex.COMPUTED_FIELDS
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
// POSTCHECK-DAG: (PRIVATE, STATIC, FINAL) redex$OE$computed:float[]
// POSTCHECK-DAG: (PRIVATE, STATIC, FINAL) redex$OE$label:java.lang.String[]
enum COMPUTED_FIELDS {
  FIRST((float) Math.sqrt(2.0), "first"),
  SECOND(1.5f, FIRST.label);

  final float computed;
  final String label;

  COMPUTED_FIELDS(float computed, String label) {
    this.computed = computed;
    this.label = label;
  }
}
// The constructor argument of REREAD_COMPUTED_FIELD.A reads
// ComputedFieldReader.value, whose initializer reads A.x back. Initializing the
// enum first throws, as the reader sees the null A; initializing the reader
// first ends with snapshot == A.x == 8.
class ComputedFieldReader {
  static int value = Integer.parseInt("8");
  static int snapshot = REREAD_COMPUTED_FIELD.A.x;
}
enum REREAD_COMPUTED_FIELD {
  A(ComputedFieldReader.value);

  final int x;

  REREAD_COMPUTED_FIELD(int x) { this.x = x; }

  static int read() { return A.x; }
}
// The same with a field holding an object.
class ObjectFieldReader {
  static Object value = new StringBuilder("8");
  static @Nullable Object snapshot = REREAD_OBJECT_FIELD.A.o;
}
enum REREAD_OBJECT_FIELD {
  A(ObjectFieldReader.value);

  final Object o;

  REREAD_OBJECT_FIELD(Object o) { this.o = o; }

  static Object read() { return A.o; }
}
// Overloaded constructors are fine when each one is simple.
// CHECK: class: redex.OVERLOADED_CTORS
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
enum OVERLOADED_CTORS {
  ONE(1),
  TWO;

  final int value;

  OVERLOADED_CTORS(int value) { this.value = value; }

  OVERLOADED_CTORS() { this.value = 42; }
}
// A constructor that only passes constants to another one is fine.
// CHECK: class: redex.DELEGATING_CTOR
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
enum DELEGATING_CTOR {
  ONE(1),
  TWO;

  final int value;

  DELEGATING_CTOR(int value) { this.value = value; }

  DELEGATING_CTOR() { this(42); }
}
// A constructor that calls a method before it delegates may have side effects.
// CHECK: class: redex.DELEGATING_CTOR_WITH_CALL
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum DELEGATING_CTOR_WITH_CALL {
  ONE("1");

  final int value;

  DELEGATING_CTOR_WITH_CALL(int value) { this.value = value; }

  DELEGATING_CTOR_WITH_CALL(String value) { this(Integer.parseInt(value)); }
}
// A constructor that passes null on to a stored field leaves that constant's
// slot null.
// CHECK: class: redex.DELEGATING_CTOR_NULL
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
enum DELEGATING_CTOR_NULL {
  ONE(new String[] {"1"}),
  NONE;

  final @Nullable Object o;

  DELEGATING_CTOR_NULL(@Nullable Object o) { this.o = o; }

  DELEGATING_CTOR_NULL() { this(null); }
}
// A constructor that computes the value it passes on to a stored field, here a
// string, would need its own store, so the enum is kept.
// CHECK: class: redex.DELEGATING_CTOR_COMPUTED
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum DELEGATING_CTOR_COMPUTED {
  ONE(new String[] {"1"}),
  DEFAULT;

  final Object o;

  DELEGATING_CTOR_COMPUTED(Object o) { this.o = o; }

  DELEGATING_CTOR_COMPUTED() { this("default"); }
}
// CHECK: class: redex.CAST_CHECK_CAST
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CAST_CHECK_CAST { ONE; }
// CHECK: class: redex.CAST_ISPUT_OBJECT
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CAST_ISPUT_OBJECT { ONE; }
// CHECK: class: redex.CAST_APUT_OBJECT
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CAST_APUT_OBJECT { ONE; }
// CHECK: class: redex.ENUM_TYPE_1
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum ENUM_TYPE_1 { ONE; }
// CHECK: class: redex.ENUM_TYPE_2
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum ENUM_TYPE_2 {
  ONE,
  TWO;
  public static void test_join() {
    Enum obj = null;
    Random random = new Random();
    int pos_rand = random.nextInt() & Integer.MAX_VALUE;
    int selector = pos_rand % 2;
    if (selector == 0) {
      obj = ENUM_TYPE_1.ONE;
    } else if (selector == 1 || selector == -1) {
      obj = ENUM_TYPE_2.TWO;
    } else if (selector > 1) {
      obj = Enum.valueOf(ENUM_TYPE_1.class, "NotReach");
    }
    // obj may be Enum, ENUM_TYPE_1 or ENUM_TYPE_2
    int res = obj.ordinal();
    if (selector == 0) {
      assertThat(res).isEqualTo(0);
    } else if (selector == 1) {
      assertThat(res).isEqualTo(1);
    }
  }
}

// CHECK: class: redex.CAST_ENUM_ARRAY_TO_OBJECT
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CAST_ENUM_ARRAY_TO_OBJECT {
  ONE;
  public static String method() {
    StringBuilder sb = new StringBuilder();
    sb.append(CAST_ENUM_ARRAY_TO_OBJECT.values());
    sb.append(String.valueOf(CAST_ENUM_ARRAY_TO_OBJECT.values()));
    return sb.toString();
  }
}

// An Object field may hold an Integer, so comparing with it keeps the enum.
// CHECK: class: redex.OBJECT_IDENTITY_SCORE
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum OBJECT_IDENTITY_SCORE { ONE; }

class ObjectIdentityComparison {
  @Nullable Object object = null;
  OBJECT_IDENTITY_SCORE score = OBJECT_IDENTITY_SCORE.ONE;
}

// An Integer and an enum agree on `instanceof Comparable` and
// `instanceof String`, so these checks let the enum be boxed.
// CHECK: class: redex.TYPE_CHECKED_SCORE
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
enum TYPE_CHECKED_SCORE { ONE, TWO; }

// An Integer is never a String, so comparing with one lets the enum be boxed.
// CHECK: class: redex.STRING_COMPARED_SCORE
// CHECK-NEXT: Access flags:
// PRECHECK-NEXT: Superclass: java.lang.Enum
// POSTCHECK-NEXT: Superclass: java.lang.Object
enum STRING_COMPARED_SCORE { ONE, TWO; }

class StringComparison {
  static boolean same(STRING_COMPARED_SCORE score, @Nullable String string) {
    return (Object) score == string;
  }
}

// Boxing could make a constant identical to an Integer with its ordinal, so
// comparing with one keeps the enum.
// CHECK: class: redex.INTEGER_COMPARED_SCORE
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum INTEGER_COMPARED_SCORE { ONE; }

// Boxing could make constants of two enums with equal ordinals identical, so
// comparing them with each other keeps both enums.
// CHECK: class: redex.CROSS_COMPARED_COLOR
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CROSS_COMPARED_COLOR { RED; }

// CHECK: class: redex.CROSS_COMPARED_SHAPE
// CHECK-NEXT: Access flags:
// CHECK-NEXT: Superclass: java.lang.Enum
enum CROSS_COMPARED_SHAPE { CIRCLE; }

class IdentityComparison {
  static boolean same(INTEGER_COMPARED_SCORE score, Integer integer) {
    return (Object) score == integer;
  }

  static boolean same(CROSS_COMPARED_COLOR color, CROSS_COMPARED_SHAPE shape) {
    return (Object) color == shape;
  }
}

class EnumHelper {
  static void inlined_method(Enum e) { int a = e.hashCode(); }

  class Cache<T> {
    @Nullable T e = (T) null;
    public @Nullable T get() { return e; }
  }
  Cache<CAST_CHECK_CAST> mCache = new Cache();
  public CAST_CHECK_CAST check_cast_method() { return mCache.get(); }

  Object i_obj;
  static Enum s_obj;
  public void put_method() {
    i_obj = CAST_ISPUT_OBJECT.ONE;
    s_obj = CAST_ISPUT_OBJECT.ONE;
  }

  public void aput_method() {
    Object[] array = new Object[10];
    array[0] = CAST_APUT_OBJECT.ONE;
    s_obj = CAST_APUT_OBJECT.ONE;
  }

  public static int my_ordinal(SCORE score) { return score.ordinal(); }

  public static <T> T notEscape(T obj) { return obj; }
}

/* Test cases */
public class EnumTransformTest {
  @Test
  public void test_interface() {
    C c = new C();
    // Method with the same name but different type of argument.
    assertThat(c.make(SCORE.TWO)).isEqualTo(5);
    assertThat(c.make(1)).isEqualTo(7);
    assertThat(c.ha(0)).isEqualTo(11);
    assertThat(c.ha(null)).isEqualTo(1);
    assertThat(c.haha().ordinal()).isEqualTo(SCORE.THREE.ordinal());
  }

  // SCORE.ordinal() is transformed.
  @Test
  public void test_increase() {
    SCORE score = SCORE.ONE;
    assertThat(score.ordinal()).isEqualTo(SCORE.ONE.ordinal());
    assertThat(score.ordinal()).isEqualTo(0);
    score = SCORE.increase(score);
    assertThat(score.ordinal()).isEqualTo(1);
    score = SCORE.increase(score);
    assertThat(score.ordinal()).isEqualTo(2);
    score = SCORE.increase(score);
    assertThat(score.ordinal()).isEqualTo(2);
    score = SCORE.increase(null);
    if (score != null) {
      assertThat(true).isEqualTo(false);
    }
  }

  // SCORE.equals(SCORE) is transformed.
  @Test
  public void test_equals() {
    SCORE a = SCORE.ONE;
    assertThat(a.equals(SCORE.ONE)).isEqualTo(true);
    SCORE b = SCORE.increase(a);
    assertThat(a.equals(b)).isEqualTo(false);
  }

  // SCORE.compareTo(SCORE) is transformed.
  @Test
  public void test_compareTo() {
    SCORE a = SCORE.ONE;
    SCORE b = SCORE.increase(a);
    assertThat(a.compareTo(b)).isEqualTo(-1);
    assertThat(b.compareTo(a)).isEqualTo(1);
    assertThat(a.compareTo(a)).isEqualTo(0);
  }

  // SCORE.values() is transformed.
  @Test
  public void test_values() {
    SCORE[] values = SCORE.values();
    assertThat(values.length).isEqualTo(3);
    assertThat(SCORE.array.length).isEqualTo(3);
    for (int i = 0; i < 3; i++) {
      assertThat(values[i].ordinal()).isEqualTo(SCORE.array[i].ordinal());
    }
  }

  @Test
  public void test_string_valueof() {
    SCORE obj;
    int rand = new Random().nextInt();
    if (rand >= 0) {
      obj = SCORE.ONE;
    } else {
      obj = null;
    }
    if (rand >= 0) {
      assertThat(String.valueOf(obj)).isEqualTo(SCORE.ONE.toString());
    } else {
      assertThat(String.valueOf(obj)).isEqualTo("null");
    }
  }

  @Test
  public void toString_regression() {
    Enum e = SCORE.ONE;
    assertThat(e.toString()).isEqualTo("UNO");
  }

  // NullPointerException.
  @Test(expected = NullPointerException.class)
  public void test_npe() {
    int a = EnumHelper.my_ordinal(null);
  }

  // [isa]get_object, [isa]put_object and new_array instructions are
  // transformed.
  @Test
  public void test_get_put() {
    C.s_score = SCORE.ONE;
    assertThat(C.s_score.ordinal()).isEqualTo(0);

    C c = new C();
    c.set(SCORE.TWO);
    assertThat(c.get().ordinal()).isEqualTo(1);

    SCORE[] scores = new SCORE[1];
    scores[0] = SCORE.THREE;
    assertThat(scores[0].ordinal()).isEqualTo(SCORE.THREE.ordinal());
  }

  // PURE_SCORE class is deleted and PURE_SCORE objects are replaced with
  // Integer objects.
  @Test
  public void test_pure_score() {
    PURE_SCORE a = PURE_SCORE.ONE;
    assertThat(a.ordinal()).isEqualTo(PURE_SCORE.ONE.ordinal());
    PURE_SCORE five = PURE_SCORE.FIVE;
    PURE_SCORE five_2 = PURE_SCORE.FIVE;
    assertThat(five.ordinal()).isEqualTo(five_2.ordinal());
    // FIVE's ordinal is above max_enum_size, so it has no $EnumUtils field.
    assertThat(PURE_SCORE.valueOf("FIVE").ordinal()).isEqualTo(4);
    assertThat(PURE_SCORE.valueOf("TWO").ordinal()).isEqualTo(1);
    switch (five) {
      case FIVE:
        break;
      default:
        assertThat(true).isEqualTo(false);
    }
  }

  @Test
  public void test_if() {
    ObjectIdentityComparison c = new ObjectIdentityComparison();
    if (c.object == c.score) {
      assertThat(true).isEqualTo(false);
    }
  }

  @Test
  public void test_toString() {
    C c = new C();
    StringBuilder sb = new StringBuilder();
    c.i_score = null;
    sb.append(c.i_score);
    sb.append(SCORE.ONE.toString());
    sb.append(SCORE.TWO);
    sb.append(SCORE.THREE);
    assertThat(sb.toString()).isEqualTo("nullUNODOSnull");
  }

  @Test(expected = NullPointerException.class)
  public void test_toString_throw() {
    C c = new C();
    c.i_score = null;
    c.i_score.toString();
  }

  enum COUNT { ONE, TWO };
  enum OBSERVED_COLOR { RED };
  enum TYPE_TESTED_COLOR { RED };

  private static boolean isNumber(Object value) { return value instanceof Number; }
  private static boolean isEnum(Object value) { return value instanceof Enum; }
  private static boolean locksInteger(Object value) {
    synchronized (value) {
      return Thread.holdsLock(Integer.valueOf(0));
    }
  }

  @Test
  public void enumObjectParameterTypeChecks() {
    assertThat(isNumber(TYPE_TESTED_COLOR.RED)).isFalse();
    assertThat(isEnum(TYPE_TESTED_COLOR.RED)).isTrue();
  }

  @Test
  public void enumLocalTypeChecks() {
    Object value = TYPE_TESTED_COLOR.RED;
    assertThat(value instanceof Number).isFalse();
    assertThat(value instanceof Enum).isTrue();
  }

  @Test
  public void enumComparedWithInteger() {
    assertThat(IdentityComparison.same(INTEGER_COMPARED_SCORE.ONE, Integer.valueOf(0)))
        .isFalse();
  }

  @Test
  public void enumsComparedWithEachOther() {
    assertThat(IdentityComparison.same(CROSS_COMPARED_COLOR.RED, CROSS_COMPARED_SHAPE.CIRCLE))
        .isFalse();
  }

  @Test
  public void enumMonitorIdentity() {
    assertThat(locksInteger(OBSERVED_COLOR.RED)).isFalse();
  }

  enum INTEGER_CHECKED_COLOR { RED };
  enum DIFFERENCE_CHECKED_COLOR { RED };

  private static boolean isInteger(Object value) { return value instanceof Integer; }
  private static boolean differ(Object left, Object right) { return left != right; }

  @Test
  public void enumObjectParameterIntegerTypeCheck() {
    assertThat(isInteger(INTEGER_CHECKED_COLOR.RED)).isFalse();
  }

  @Test
  public void enumObjectParameterIdentityDifference() {
    assertThat(differ(DIFFERENCE_CHECKED_COLOR.RED, Integer.valueOf(0))).isTrue();
  }

  private static boolean isComparable(Object value) { return value instanceof Comparable; }
  private static boolean isString(Object value) { return value instanceof String; }

  @Test
  public void enumTypeChecksThatBoxingKeeps() {
    assertThat(isComparable(TYPE_CHECKED_SCORE.ONE)).isTrue();
    assertThat(isString(TYPE_CHECKED_SCORE.TWO)).isFalse();
  }

  @Test
  public void enumComparedWithString() {
    assertThat(StringComparison.same(STRING_COMPARED_SCORE.ONE, "ONE")).isFalse();
    assertThat(StringComparison.same(STRING_COMPARED_SCORE.TWO, null)).isFalse();
  }

  @Test
  public void test_hashCode() {
    SCORE.ONE.hashCode();
    SCORE.TWO.hashCode();
    SCORE.THREE.hashCode();
    // Test an enum that doesn't directly call `Enum.toString()`.
    COUNT.ONE.hashCode();
    COUNT.TWO.hashCode();
  }

  @Test
  public void test_valueOf() {
    String name = SCORE.ONE.name();
    SCORE s = SCORE.valueOf(name);
    assertThat(s.ordinal()).isEqualTo(SCORE.ONE.ordinal());
    s = SCORE.valueOf("TWO");
    assertThat(s.ordinal()).isEqualTo(SCORE.TWO.ordinal());
    s = SCORE.valueOf("THREE");
    assertThat(s.ordinal()).isEqualTo(SCORE.THREE.ordinal());
  }

  @Test(expected = IllegalArgumentException.class)
  public void test_valueOf_exception() {
    SCORE.valueOf("ZERO");
  }

  @Test
  public void test_join_with_multitypes() {
    ENUM_TYPE_2.test_join();
  }

  @Test
  public void test_non_escape_invocation() {
    SCORE one = SCORE.ONE;
    SCORE obj = EnumHelper.notEscape(one);
    assertThat(one.ordinal()).isEqualTo(obj.ordinal());
  }

  @Test
  public void virtual_method() {
    assertThat(SCORE.THREE.is_max()).isEqualTo(true);
  }

  @Test
  public void instance_fields() {
    assertThat(SCORE.ONE.myOtherField).isEqualTo("UNO");
    assertThat(SCORE.TWO.myOtherField).isEqualTo("DOS");
    assertThat(SCORE.THREE.myOtherField).isEqualTo(null);
    assertThat(SCORE.ONE.myField).isEqualTo(11);
    assertThat(SCORE.TWO.myField).isEqualTo(12);
    assertThat(SCORE.THREE.myField).isEqualTo(13);
  }

  @Test
  public void null_enum_value() {
    // PRECHECK:  check-cast {{.*}}, redex.SCORE
    // POSTCHECK: check-cast {{.*}}, java.lang.Integer
    SCORE score_obj = (SCORE) null;
    // CHECK: SCORE.increase
    SCORE.increase(null);
    // CHECK: sput-object {{.*}} redex.C.s_score
    C.s_score = null;
    C c_obj = new C();
    // CHECK: iput-object {{.*}} redex.C.i_score
    c_obj.i_score = null;
    // It's possible that a null value is used as Enum and candidate enum
    // type at the same time.
    SCORE null_ptr = null;
    SCORE.increase(null_ptr);
    CAST_PARAMETER.method_accepts_enum_arg(null_ptr);
  }

  @Test
  public void test_hashCode_values() {
    assertThat(COUNT.ONE.hashCode()).isEqualTo(COUNT.ONE.hashCode());
    assertThat(COUNT.ONE.hashCode()).isNotEqualTo(COUNT.TWO.hashCode());
    assertThat(SCORE.ONE.hashCode()).isNotEqualTo(SCORE.TWO.hashCode());
    assertThat(SCORE.TWO.hashCode()).isNotEqualTo(SCORE.THREE.hashCode());
    // Same ordinal, different enums.
    assertThat(SCORE.ONE.hashCode()).isNotEqualTo(COUNT.ONE.hashCode());
  }

  // The hashCode substitute does not look up the constant's name, so COUNT,
  // whose name is never used, gets no name substitute.
  // POSTCHECK-LABEL: class: redex.EnumTransformTest$COUNT
  // POSTCHECK-NOT: redex$OE$name
  // POSTCHECK: method: direct redex.EnumTransformTest$COUNT.redex$OE$hashCode:(java.lang.Integer)int
  // POSTCHECK: invoke-virtual {{.*}} java.lang.Integer.intValue:()int
  // POSTCHECK-NEXT: move-result [[SRC:v[0-9]+]]
  // POSTCHECK-NEXT: mul-int/lit16 [[MUL:v[0-9]+]], [[SRC]], #int -25033
  // POSTCHECK-NEXT: add-int/lit16 [[ADD:v[0-9]+]], [[MUL]], #int 1771
  // POSTCHECK-NEXT: ushr-int/lit8 [[SHR:v[0-9]+]], [[ADD]], #int 16
  // POSTCHECK-NEXT: xor-int{{(/2addr)?}} [[DST:v[0-9]+]], {{.*}}
  // POSTCHECK-NEXT: return [[DST]]
  // POSTCHECK-NOT: redex.EnumTransformTest$COUNT.redex$OE$name

  @Test
  public void array_cloned_to_object() {
    ARRAY_CLONED_TO_OBJECT[] values = {ARRAY_CLONED_TO_OBJECT.ONE};
    Object copy = ARRAY_CLONED_TO_OBJECT.snapshot(values);
    assertThat(copy == values).isFalse();
    assertThat(((Object[]) copy).length).isEqualTo(1);
  }

  @Test
  public void inherited_method_call() {
    assertThat(INHERITED_METHOD_CALL.declaringClass(INHERITED_METHOD_CALL.ONE)
                   .isEnum())
        .isTrue();
  }

  @Test
  public void computed_fields() {
    assertThat(COMPUTED_FIELDS.FIRST.computed).isEqualTo((float) Math.sqrt(2.0));
    assertThat(COMPUTED_FIELDS.SECOND.computed).isEqualTo(1.5f);
    assertThat(COMPUTED_FIELDS.FIRST.label).isEqualTo("first");
    assertThat(COMPUTED_FIELDS.SECOND.label).isEqualTo("first");
  }

  // Reading the enum first runs its initializer, which triggers the reader's.
  // That one reads A before <clinit> assigns it and throws on the null A, as in
  // the original program. Were the enum boxed, the reader would see the boxed A
  // and read 0 from its unwritten array slot. If the reader's initializer ran
  // first instead, the snapshot would be the value the field holds.
  @Test
  public void computed_field_read_back_by_triggered_initializer() {
    int x;
    try {
      x = REREAD_COMPUTED_FIELD.read();
    } catch (ExceptionInInitializerError e) {
      assertThat(e.getCause()).isInstanceOf(NullPointerException.class);
      return;
    }
    assertThat(x).isEqualTo(ComputedFieldReader.value);
    assertThat(ComputedFieldReader.snapshot).isEqualTo(x);
  }

  // Reading the enum first runs its initializer, which triggers the reader's.
  // That one reads A before <clinit> assigns it and throws on the null A, as in
  // the original program. Were the enum boxed, the reader would see the boxed A
  // and read null from its unwritten array slot. If the reader's initializer
  // ran first instead, the snapshot would be the object the field holds.
  @Test
  public void object_field_read_back_by_triggered_initializer() {
    Object o;
    try {
      o = REREAD_OBJECT_FIELD.read();
    } catch (ExceptionInInitializerError e) {
      assertThat(e.getCause()).isInstanceOf(NullPointerException.class);
      return;
    }
    assertThat(o).isSameAs(ObjectFieldReader.value);
    assertThat(ObjectFieldReader.snapshot).isSameAs(o);
  }

  @Test
  public void interface_methods() {
    assertThat(POLYGON.TRIANGLE.sides()).isEqualTo(3);
    assertThat(POLYGON.SQUARE.sides()).isEqualTo(4);
    assertThat(SHAPE_ARGUMENT.sidesOf(SHAPE_ARGUMENT.CIRCLE)).isEqualTo(0);
    assertThat(SHAPE_INSTANCE_OF.isShape(SHAPE_INSTANCE_OF.CIRCLE)).isTrue();
    assertThat(LABELED_SHAPE.label()).isEqualTo("shape");
  }

  @Test
  public void stored_fields() {
    assertThat(STORED_FIELDS.FIRST.boxed.intValue()).isEqualTo(1000);
    assertThat(STORED_FIELDS.FIRST.boxed == STORED_FIELDS.BOXED).isTrue();
    assertThat(STORED_FIELDS.SECOND.boxed == null).isTrue();
    assertThat(STORED_FIELDS.FIRST.strings).containsExactly("a", "b");
    assertThat(STORED_FIELDS.SECOND.strings == null).isTrue();
    assertThat(STORED_FIELDS.FIRST.computed).isEqualTo(1.5f);
    assertThat(STORED_FIELDS.SECOND.computed).isEqualTo((float) Math.sqrt(2.0));
    assertThat(AMOUNT.ONE.n.intValue()).isEqualTo(1);
    assertThat(AMOUNT.HALF.n.doubleValue()).isEqualTo(0.5);
    assertThat(AMOUNT.HALF.n == AMOUNT.HALF_NUMBER).isTrue();
    assertThat(STORED_OTHER_ENUM.ONE.target.toString()).isEqualTo("TARGET");
    assertThat(STORED_SELF.ONE.self == STORED_SELF.ONE).isTrue();
    assertThat(STORED_UPCAST_IN_CTOR.ONE.target.toString()).isEqualTo("TARGET");
    assertThat(STORED_BOXED_ENUM.ONE.t.ordinal()).isEqualTo(1);
    assertThat(STORED_BOXED_ENUM.ONE.t.name()).isEqualTo("Y");
  }

  @Test
  public void overloaded_ctors() {
    assertThat(OVERLOADED_CTORS.ONE.value).isEqualTo(1);
    assertThat(OVERLOADED_CTORS.TWO.value).isEqualTo(42);
  }

  @Test
  public void delegating_ctors() {
    assertThat(DELEGATING_CTOR.ONE.value).isEqualTo(1);
    assertThat(DELEGATING_CTOR.TWO.value).isEqualTo(42);
    assertThat(DELEGATING_CTOR_WITH_CALL.ONE.value).isEqualTo(1);
    assertThat((String[]) DELEGATING_CTOR_NULL.ONE.o).containsExactly("1");
    assertThat(DELEGATING_CTOR_NULL.NONE.o).isNull();
    assertThat((String[]) DELEGATING_CTOR_COMPUTED.ONE.o).containsExactly("1");
    assertThat(DELEGATING_CTOR_COMPUTED.DEFAULT.o).isEqualTo("default");
  }
}
