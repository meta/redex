---
id: usage
title: Usage
sidebar_position: 4
---

## Basic Usage

To use ReDex, first build your app and find the APK for it.  Then the simplest
invocation, with a [config file](config.md), is:
```
[python3] redex.py -c path/to/your.config path/to/your.apk \
  -o path/to/output.apk
```
A more complete invocation with:
* the default configuration setting [config/default.config](https://github.com/facebook/redex/blob/master/config/default.config)
* access to the Android SDK tools
```
[python3] redex.py -c default.config \
  --android-sdk-path path/to/android/sdk \
  path/to/your.apk -o path/to/output.apk
```
The full set of options can be found with
```
[python3] redex.py --help
```

From here, you may want to read the [configuration guide](config.md) and details
about the [passes](passes.md).

The result `output.apk` should be smaller and faster than the
input.

## Tracing

If you want some statistics about each pass, you can turn on tracing:
```
export TRACE=1
```
More specifically, tracing has [categories](https://github.com/facebook/redex/blob/c5d5651b8b3ae9fda7b3305de9f55e1b82077a2d/libredex/Trace.h#L20)
and levels. For a `TRACE(X, Y, msg)` statement in the code to be logged,
category `X` must have level `Y` or higher:
```
export TRACE=X:1,Y:2,Z:3
```
The output of tracing can also be redirected to a file with the `TRACEFILE`
variable:
```
export TRACEFILE=/path/to/trace.txt
```
