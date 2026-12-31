/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

package com.crossapp.graphql.facebook.calls;

import com.facebook.redex.annotations.SafeStringDef;
import java.lang.annotation.ElementType;
import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.annotation.Target;

// The input enum typedef GraphQL codegen generates for the enum `Foo` of the
// schema whose Android packages share the root `com.crossapp.graphql.facebook`.
@Retention(RetentionPolicy.RUNTIME)
@SafeStringDef
@Target({ElementType.METHOD, ElementType.FIELD, ElementType.PARAMETER, ElementType.LOCAL_VARIABLE, ElementType.TYPE_USE})
public @interface Foo {
  String ACTIVE = "ACTIVE";
  String INACTIVE = "INACTIVE";
}
