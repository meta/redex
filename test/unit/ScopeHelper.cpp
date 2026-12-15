/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ScopeHelper.h"

#include "Creators.h"

namespace {

/**
 * Build a DexClass for java.lang.Object
 */
DexClass* create_java_lang_object() {
  auto* obj_t = type::java_lang_Object();
  auto* obj_cls = type_class(obj_t);
  if (obj_cls != nullptr) {
    return obj_cls;
  }

  // create a DexClass for java.lang.Object
  ClassCreator creator(obj_t);
  creator.set_access(ACC_PUBLIC);
  creator.set_external();
  obj_cls = creator.create();

  // create the following methods:
  // protected java.lang.Object.clone()Ljava/lang/Object;
  // public java.lang.Object.equals(Ljava/lang/Object;)Z
  // protected java.lang.Object.finalize()V
  // public final native java.lang.Object.getClass()Ljava/lang/Class;
  // public native java.lang.Object.hashCode()I
  // public final native java.lang.Object.notify()V
  // public final native java.lang.Object.notifyAll()V
  // public java.lang.Object.toString()Ljava/lang/String;
  // public final java.lang.Object.wait()V
  // public final java.lang.Object.wait(J)V
  // public final native java.lang.Object.wait(JI)V

  // Loading the well-known methods may already have created a pure ref for
  // one of these methods. `DexClass::add_method` accepts only a definition,
  // so a pure ref becomes an external method definition first.
  const auto add_method = [&](const char* name, DexProto* proto,
                              DexAccessFlags access) {
    auto* method = DexMethod::make_method_downcast(
        obj_t, DexString::make_string(name), proto);
    if (!method->is_concrete() && !method->is_external()) {
      method->set_access(access);
      method->set_virtual(true);
      method->set_external();
    }
    obj_cls->add_method(method);
  };

  auto* void_args = DexTypeList::make_type_list({});
  auto* void_void = DexProto::make_proto(type::_void(), void_args);
  add_method("clone", DexProto::make_proto(type::java_lang_Object(), void_args),
             ACC_PROTECTED);
  add_method("equals",
             DexProto::make_proto(
                 type::_boolean(),
                 DexTypeList::make_type_list({type::java_lang_Object()})),
             ACC_PUBLIC);
  add_method("finalize", void_void, ACC_PROTECTED);
  add_method("getClass",
             DexProto::make_proto(type::java_lang_Class(), void_args),
             ACC_PUBLIC | ACC_FINAL | ACC_NATIVE);
  add_method("hashCode", DexProto::make_proto(type::_int(), void_args),
             ACC_PUBLIC | ACC_NATIVE);
  add_method("notify", void_void, ACC_PUBLIC | ACC_FINAL | ACC_NATIVE);
  add_method("notifyAll", void_void, ACC_PUBLIC | ACC_FINAL | ACC_NATIVE);
  add_method("toString",
             DexProto::make_proto(type::java_lang_String(), void_args),
             ACC_PUBLIC);
  add_method("wait", void_void, ACC_PUBLIC | ACC_FINAL);
  add_method("wait",
             DexProto::make_proto(type::_void(),
                                  DexTypeList::make_type_list({type::_long()})),
             ACC_PUBLIC | ACC_FINAL);
  add_method("wait",
             DexProto::make_proto(
                 type::_void(),
                 DexTypeList::make_type_list({type::_long(), type::_int()})),
             ACC_PUBLIC | ACC_FINAL | ACC_NATIVE);

  return obj_cls;
}

} // namespace

DexClass* create_class(DexType* type,
                       DexType* super,
                       const std::vector<DexType*>& interfaces,
                       DexAccessFlags access,
                       bool external) {
  ClassCreator creator(type);
  creator.set_access(access);
  if (external) {
    creator.set_external();
  }
  if (super == nullptr) {
    super = type::java_lang_Object();
  }
  creator.set_super(super);
  for (const auto& interface : interfaces) {
    creator.add_interface(interface);
  }
  return creator.create();
}

Scope create_empty_scope() {
  Scope scope;
  create_java_lang_object();
  return scope;
}

DexClass* create_internal_class(DexType* type,
                                DexType* super,
                                const std::vector<DexType*>& interfaces,
                                DexAccessFlags access /*= ACC_PUBLIC*/) {
  return create_class(type, super, interfaces, access, false);
}

DexClass* create_external_class(DexType* type,
                                DexType* super,
                                const std::vector<DexType*>& interfaces,
                                DexAccessFlags access /*= ACC_PUBLIC*/) {
  return create_class(type, super, interfaces, access, true);
}

DexMethod* create_abstract_method(DexClass* cls,
                                  const char* name,
                                  DexProto* proto,
                                  DexAccessFlags access /*= ACC_PUBLIC*/) {
  access = access | ACC_ABSTRACT;
  auto* method = dynamic_cast<DexMethod*>(DexMethod::make_method(
      cls->get_type(), DexString::make_string(name), proto));
  method->make_concrete(access, std::unique_ptr<IRCode>(nullptr), true);
  cls->add_method(method);
  return method;
}

DexMethod* create_empty_method(DexClass* cls,
                               const char* name,
                               DexProto* proto,
                               DexAccessFlags access /*= ACC_PUBLIC*/) {
  MethodCreator mcreator(cls->get_type(), DexString::make_string(name), proto,
                         access);
  auto* main_block = mcreator.get_main_block();
  auto* rtype = proto->get_rtype();
  if (rtype == type::_void()) {
    main_block->ret_void();
  } else {
    auto null_loc = mcreator.make_local(rtype);
    main_block->load_null(null_loc);
    main_block->ret(null_loc);
  }
  auto* method = mcreator.create();
  cls->add_method(method);
  return method;
}

DexMethod* create_throwing_method(DexClass* cls,
                                  const char* name,
                                  DexProto* proto,
                                  DexAccessFlags access /*= ACC_PUBLIC*/) {
  MethodCreator mcreator(cls->get_type(), DexString::make_string(name), proto,
                         access);
  auto* main_block = mcreator.get_main_block();
  auto null_loc = mcreator.make_local(type::java_lang_Object());
  main_block->load_null(null_loc);
  main_block->throwex(null_loc);
  auto* method = mcreator.create();
  cls->add_method(method);
  return method;
}
