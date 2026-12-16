# Last-reference dispatch and reference tracing

The `objectdrop` generator reads `_Py_Dealloc` from
`Objects/object.c`, `object_dealloc` from `Objects/typeobject.c` and
the common inline `Py_TYPE` from both preprocessed files. It checks
the definitions and signatures, the offsets and types of
`tp_dealloc` and `tp_free`, and the global tracer layout and event
constants against CPython 3.13.15 on the pinned target. The two
deallocation bodies require no source rewrite.

## Where reentry can happen

`ObjectDrop.wp__Py_Dealloc_from` reads the current type and saves
its destructor. It then visits the reference tracer. A registered
tracer is a real indirect call with the object, the DESTROY event
and the tracer's context pointer. The proof hands the object and
both dispatch fields back to the caller before that call. The
continuation may account for changes caused by reentry. Once the
tracer returns, the saved function pointer is invoked without
reading the object again.

`ObjectFreeSlot.wp_object_dealloc_from` concerns a second dispatch.
The base destructor reloads the current type, reads `tp_free` and
calls it. A caller reasoning about a mutating tracer must justify
this lookup in the resulting state. The full-permission variants
preserve the writable type field until the final free call.

`ReferenceTrack.wps_reftracer_track` verifies the common four blocks
of the tracer macro. The generated allocation and deallocation
control-flow graphs each discharge their own lookup equalities.
`ReferenceCreate.wp__Py_NewReference_trace` also covers an enabled
tracer. It passes CREATE after writing a count of one. Neither
the creation nor the destruction theorem assumes arbitrary tracer
code is effect-free. Each requires an explicit WP when a hook is
registered. The disabled path checks the null function field.

## A complete temporary bytes lifetime

`ObjectRelease.wp_release_block` starts from the sole reference to
an object with the base destructor, an object-domain free slot and
a disabled tracer. Recombining the two count halves permits the
full eight-byte access. At count one the signed immortality check
is in range. `Py_DECREF` stores zero before the destruction path.
The free callback receives the reassembled allocation, including
the zero count and type word. No later step reads freed memory.

`BytesRelease.wp_release_private_bytes` instantiates this for
[private bytes](cpython-bytes-new.md). It returns every owned byte,
including the terminator, unused writer capacity and hash field.
`BytesTemporary.temporary_writer` connects the initial construction
and the final release at writer cleanup. A saturated class count,
the two realized slots and the disabled tracer are recovered.
The proof assumes the realized `PyBytes_Type` uses
`object_dealloc` and `PyObject_Free`. In the pinned source its
destructor slot starts empty and the free slot names
`PyObject_Del`. Verifying type initialization and inheritance is a
separate obligation. A native check confirmed these two effective
slots and the saturated count on the target.

## From a wide input to a repeated UTF-8 read

`Latin1ReserveClients.wp_wide_to_latin_utf8_reserved` links the
generated wide constructor client with two calls to the generated
UTF-8 client. It covers at least two Latin-1 code points including
a non-ASCII point. The reservation must satisfy
`2 * length ≤ PY_SSIZE_T_MAX - 33`. This sufficient condition avoids
the bytes-constructor overflow diagnostic. The encoder itself tests
the weaker bound `length ≤ PY_SSIZE_T_MAX / 2`.

The proof reuses the same object-domain allocator table for the
Unicode and temporary bytes allocations and the same clear exception
reserve for every potential failure. A growth request uses private
bytes when it exceeds 512 bytes. Cache storage comes from the
separate memory-domain table. On cache allocation failure the
temporary object is already gone before the reporter runs.
Allocation failures go through `PyErr_NoMemory`, which installs the
selected reserve exception. Success preserves the clear reserve and
returns a loan on the cached bytes through the second read.

The theorem includes the CPython allocation and free dispatchers.
It assumes fixed tables and callback contracts, the initial heap
and reserve data, the code and slot entries, and the project's
memory primitives and Unicode accessors. It does not establish a
complete allocator implementation, startup state or destruction of
the returned Unicode object.
