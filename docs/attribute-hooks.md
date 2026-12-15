# Capturing attribute hooks

The Python class slot in CPython 3.13.15 looks up `__getattr__` on the
receiver's class before it calls `__getattribute__`. It retains the raw
descriptor. It binds the descriptor only after the primary operation has
reported a miss, at which point the class can already have changed.
See `_Py_slot_tp_getattr_hook` and `call_attribute` in
`Objects/typeobject.c`.

`Runtime/AttributeHook.v` separates three paths.

* With no fallback, ordinary method invocation handles
  `__getattribute__`. Its exception propagates.
* With a fallback and the default primary, the generic probe can detect
  a missing plain field without constructing an exception. A descriptor
  or a complex name can have effects. The binding accounts for
  suppression and cleanup inside those probes.
* A custom primary prepares its target, calls it and releases both the
  target and the raw primary descriptor. A matching `AttributeError`
  then runs cleanup before fallback binding. A hit or another exception
  skips the fallback call.

All three paths preserve the distinction between the primary's error
and an error produced by the fallback. The outer optional lookup can
apply its own filter to the resulting error. An ordinary getter returns
the fallback's error directly.

`Iris/CapturedMethod.v` gives raw descriptor capture and target preparation
separate contracts. Preparing a saved descriptor needs its ownership and a
receiver. An old class-field equality cannot justify the current binding
of either object. `Iris/AttributeProbe.v` composes the default and custom
paths. `Iris/AttributeHook.v` releases the fallback on success and on
failure, then connects the selected class slot to the existing lookup
contracts. The implementation still supplies evidence for its slot
selection, descriptor operations, calls and reference releases.

## A replacement during lookup

`Runtime/HookOverride.v` fixes a concrete class and event history. During
the first lookup the primary replaces its class's `__getattr__` and
raises. Its captured predecessor binds after the exception is cleared.
The getter supplies a callable that takes only the name and returns it.
The second lookup selects the new function, passes the receiver and name,
and returns the receiver.

`Iris/HookOverride.v` proves a matching sequence of object graph updates.
An independent root keeps the old descriptor alive after replacement.
The descriptor can be retired after the first result is rooted. The
caller retains the original name and receiver as well as a separate root
for each aliased result.

`examples/lookup/Hooks.v` specializes the generated ordinary getter,
optional getter and presence clients to that history. The native tests
also cover a nonmatching error, a hit that skips binding and the
difference between a plain miss and a descriptor raising a subclass of
`AttributeError`.
