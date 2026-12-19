# CPython finalizer dispatch

The `finalizer` projection extracts `PyObject_CallFinalizerFromDealloc`,
`PyObject_CallFinalizer` and their inline helpers from the pinned
3.13.15 `Objects/object.c` translation unit. It checks the signatures
and layouts against the native headers. The `tp_finalize` slot is at
byte 392. The preprocessed bodies are retained after the generated
Caesium definitions. The disabled assertions disappear, while the
enabled assertion with a file, line and function name stays in place.
The proof starts from count zero and proves that branch unreachable.

## Temporary resurrection

`FinalizerCount` and `FinalizerTemporary` prove the eight-byte
`Py_REFCNT` loads and conditional `Py_SET_REFCNT` stores. The caller
holds the whole mutable count word for a mortal object. The initial
store changes zero to one. After the callback,
`_PyObject_ResurrectEnd` subtracts one without calling a destructor
and tests the resulting count. An immortal word skips the store.

`FinalizerFromDealloc` accounts for both return paths, including the
empty `_Py_ResurrectReference` body in this build without
`Py_TRACE_REFS`. Status 0 allows deallocation to continue. Status -1
means that the object survived. It does not report a Python error.

`FinalizerRun.wp_finalize_mortal` links these bodies to the dispatcher
and the original signed `_Py_IsImmortal` from `ReleaseCode`. If the
slot returns a count of `n` in 1 through `INT32_MAX`, the resulting
count is exactly `n - 1`. Retaining an extra reference makes the
status -1. The bound keeps the signed narrowing in range.
`wp_run_finalizer` exposes the count-test obligation explicitly so
the checked [unsigned sign-bit specialization](reference-counts.md)
can also be used on larger 32-bit counts.

## Slot and GC header

`FinalizerDispatch.wp_PyObject_CallFinalizer` reads the type and
checks the slot. A null slot returns before reading the flags. For
a non-null slot, the proof uses `GCNewCode`'s extraction of the same
`_PyType_HasFeature` inline from `object.c`. Both projections validate
`tp_flags` at byte 168. A non-GC type skips all GC header accesses.
For a GC type the low bit of the previous-link word suppresses an
already finalized object.

The call branch reloads the method and gives the callback all the
borrowed fields. `FinalizerTail` rereads the cached type's flags
afterward. Only the resulting flags determine whether to mark the
receiver. The callback may return a changed previous-link word.
`FinalizerMark` proves that setting the bit preserves every higher
bit and that a subsequent check observes the mark. It treats the OR
result as an integer and does not infer pointer provenance from it.

`FinalizerSkip.wp_skip_marked` reuses the newly marked header on a
subsequent deallocation. For the same GC flags it proves a zero
result without any premise for the slot implementation. This step
starts from the subsequent zero count, after intervening releases.

## A generated callback on a dying exception

`ExceptionFinalize.wp_finalize_saved_context` starts at the real
deallocation bridge and takes the
[registered graph at the last drop](cpython-exception-fields.md).
The owner has no remaining roots or incoming edges. Its non-null
context and the raised exception refer to the same child. The
`tp_finalize` address resolves directly to the generated
`client_protected_clear`.

`ExceptionDyingCounts` separates out the child's count from the
other live objects. The incoming context edge and the indicator's
root give at least two occurrences, even with no client reference.
`ExceptionSharedClear` checks the getter increment, both decrements,
the field store, the indicator transfer and the exact resulting
child count, including saturation. Neither child decrement can
trigger another callback. The temporary owner count stays separate
and is exactly one on return from the callback.

The linked proof returns status zero and the owner count at zero.
The registered state has a null context and retains the raised
exception. The finalizer bit is set on GC objects. The proof does
not assume that the generated callback, field helpers, reference
operations or indicator accessors already satisfy API contracts.
The child's decrement uses the checked sign-bit helper. The owner
uses the signed test on zero and one. The theorem stops before the
subtype deallocator resumes and frees the owner.

## Native checks

The [Limited API adapter](../examples/fields/inspect.c) installs
the generated `client_protected_clear` as the actual `tp_finalize`
of a heap exception type. It checks the slot address and drops
the last ordinary reference with a pending exception aliasing the
context. The indicator is preserved.

A second [test](../examples/fields/check_fields.py) makes release
of the context run another finalizer. A weak reference lets that
finalizer rescue the owner. It observes the owner already cleared
and still unmarked. The survivor is marked by the time control
returns. On the second drop, the context is released only after
weak references have gone away. This native experiment also
exercises CPython's subtype deallocation, weak references and Python
callback machinery, which remain outside the dispatcher proof.
