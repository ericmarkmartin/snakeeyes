# CPython buffer ownership

The [buffer contracts](buffer-access.md) separate storage, ownership
of an exporter reference and permission to touch the data. The CPython
proofs connect these contracts to code extracted from `Objects/abstract.c`
and `Objects/bytesobject.c` in CPython 3.13.15.

## Acquiring a view

[BufferGet.v](../implementations/cpython/BufferGet.v) proves
`wp_PyObject_GetBuffer`. The proof covers all C `int` flags. CPython
rejects exactly 256 and 512 at the access-mode check. A combined request
can share one of those bits and still reach the exporter.

The implementation loads `ob_type`, then `tp_as_buffer`. If the table
is null the second check short-circuits. Otherwise CPython tests
`bf_getbuffer`, reads it again for the indirect call, passes the original
object, descriptor and flags, and returns the slot's integer status.
[BufferMethods.v](../implementations/cpython/BufferMethods.v) borrows
the fields for selection and restores the runtime resources before the
call. This lets callbacks change the world, including by running Python.

The representation must justify those field reads. An installed slot
must implement its own `get_effect`. On success it supplies a conforming
descriptor and a ticket for the **actual owner**, which can differ from
the receiver. On failure it returns the descriptor storage and a pending
exception. The two branches without a slot call use explicit contracts
for the bad-argument diagnostic and the formatted type error.

## Filling and registering a descriptor

[BufferFill.v](../implementations/cpython/BufferFill.v) proves
`wp_PyBuffer_FillInfo`. Its caller supplies all 80 writable descriptor
bytes. The resulting bounds rule out a null view, including the obsolete
null-view diagnostic. A bad access mode or a request to write a read-only
buffer fails before the first descriptor store. The bad-argument helper
and `PyErr_SetString` still have explicit contracts.

On success the proof accounts for every field and the original integer
flags. In particular, the strides mask requires both bits 16 and 8.
When requested, shape points to the descriptor's own `len` and strides
points to `itemsize`. These inline arrays share their backing words
with the corresponding scalar fields. The optional format points to
the byte string `"B"`. A fractional permission lets the runtime supply
that same string to multiple views.

[BufferFillClients.v](../implementations/cpython/BufferFillClients.v)
links the generated C client to the implementation.
`wp_counted_fill_client` also verifies the nullable owner path through
`_Py_XNewRef`, `Py_XINCREF` and `Py_INCREF`. A null owner needs no
reference. For a live exporter the proof returns a new counted root.

[BufferInstall.v](../implementations/cpython/BufferInstall.v) moves this
root into a fresh export ticket without changing the physical count.
[BufferFillExport.v](../implementations/cpython/BufferFillExport.v)
uses this step to prove `wp_fill_and_register` for an exporter that calls
`PyBuffer_FillInfo` directly. The exported descriptor satisfies the
request on success. On failure the caller recovers the storage and the
pending exception. The ticket does not grant data access.

## Releasing a view

[BufferRelease.v](../implementations/cpython/BufferRelease.v) proves
`wp_PyBuffer_Release`. It selects `bf_releasebuffer` from the current
owner's type. A present callback receives the active view and can change
the world. Its contract requires that it retire the registration, leave
the descriptor writable and return the owner's existing reference.
Without a callback the registration is retired directly. Both paths
preserve the incoming exception indicator.

[BufferStorage.v](../implementations/cpython/BufferStorage.v) proves
the store of null to `view->obj` and reconstructs all 80 descriptor
bytes. The proof tracks that store before `Py_DECREF`, including when
the drop can run a finalizer. Only the owner cell has specified contents
after release. The separate `wp_release_unowned` theorem in
[BufferReleaseFrame.v](../implementations/cpython/BufferReleaseFrame.v)
covers the early return for an already-null owner.

[BufferRegistration.v](../implementations/cpython/BufferRegistration.v)
instantiates retirement without a hook using the
[export ticket](buffer-exports.md) and its object root. The root passes
to the actual decrement proof, so removing the ticket alone does not
change the physical count. `wp_registered_release` uses the unsigned
sign-bit specialization and full count-word permissions from
[reference counts](reference-counts.md). It leaves the final deallocator
as a premise. The exporter must return the five words after `ndim` from
its private descriptor resources on retirement. The specialization
stores the authoritative ticket table separately from the object heap.

## C clients

[BufferAccessClients.v](../implementations/cpython/BufferAccessClients.v)
links the generated acquisition, release and size clients to both
dispatchers. The stack client allocates its own descriptor and recovers
the entire frame on every exit. The known-size theorem uses evidence
about the acquisition result to determine the saved byte count, even
if a release hook mutates the object.

## A verified bytes exporter

[BytesClients.v](../implementations/cpython/BytesClients.v) proves
`wp_bytes_stack_size`. For a known immutable bytes object, the C client
allocates a view on the stack, acquires it with `PyBUF_SIMPLE`, saves
`view.len`, releases the view and returns the exact byte count. It
recovers its original root, the receiver fact and the same logical
object heap with a clear exception indicator.

[BytesHeap.v](../implementations/cpython/BytesHeap.v) describes a fixed
subset of live objects with known immutable lengths. It supplies
`ob_type` and `ob_size` for those objects and the type's shared
`tp_as_buffer` table. The get slot points to
`bytes_buffer_getbuffer` and the release slot is null. The rest of the
heap can contain other kinds of objects. The proof assumes this initial
representation, including counts, the registration table and the
shared format literal. It covers neither allocation nor initialization
of the interpreter's type tables.

[BytesBuffer.v](../implementations/cpython/BytesBuffer.v) verifies the
slot from `Objects/bytesobject.c`. It takes the address of `ob_sval`
at offset 32 and uses the extracted `Py_SIZE` to read the length.
CPython can allocate just 33 + *n* bytes for a string of length *n*,
even though the structure's padded size is 40. The proof uses pointer
arithmetic on the checked field offset and requires only the initial
33 bytes in bounds. This includes empty and short inputs. It never
reads character data or supplies permission to do so.

[BytesAccess.v](../implementations/cpython/BytesAccess.v) connects the
slot to acquisition and release for arbitrary flags. This version uses
a `PyBuffer_FillInfo` contract, the bad-argument helper and a possible
final deallocator. The size client uses a more specific proof.

* [BytesSimple.v](../implementations/cpython/BytesSimple.v) links the
  get dispatcher, type and size helpers, slot, descriptor fill and all
  three retain helpers. The actual request has zero flags, so
  [BufferValidFill.v](../implementations/cpython/BufferValidFill.v)
  rules out the error branches before they require diagnostic code.
* [BytesOwner.v](../implementations/cpython/BytesOwner.v) keeps the
  caller's existing root separate from the temporary ticket. That root
  rules out a last-reference drop in `counted_release_one`. The proof
  follows the physical decrement and the verified unsigned immortal-bit
  test. It allows a count that crossed the saturation threshold to stay
  immortal, so the logical result does not require identical count bytes.

The stack theorem needs only the generated function entries and the
specified heap resources. It assumes no behavior for external calls.
The `bytesbuffer` generator checks the preprocessed slot-table
initializer, field layouts and function signatures. CPython casts the
bytes-specific function to `getbufferproc`. The link uses the same
pointer representation for `PyBytesObject *` and `PyObject *` in
Caesium. The proof does not justify that function-pointer cast in the
ISO C source language.

## Extraction and linking

The `buffer` mode in
[generate-cpython-runtime](../scripts/generate-cpython-runtime)
checks the pinned prototypes, callback types, structure layouts and
each visible field. The reduced translation names the diagnostic
literals and the byte format string. Their addresses and contents are
linking obligations. It removes one disabled assertion from the
acquisition path.

The missing-slot branch calls `PyErr_Format` with one type-name
argument. The frontend cannot translate its variadic call directly.
The generator checks the sole call against the exact preprocessed text
and checks the original variadic prototype. It builds an inline adapter
with the fixed arguments, checking that the original and adapted
translation units produce byte-identical optimized native object files.
The Caesium projection calls an external function with that fixed
signature. Its explicit `no_buffer_spec` requires the format literal,
the exception-class cell and the type-name string. This leaves the
adapter's behavior and the implementation of variadic formatting
outside the proof. The comparison relies on the pinned compiler and
target ABI.
