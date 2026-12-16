# Bytearray data and exported buffers

These proofs use CPython 3.13.15 with the GIL on the pinned 64-bit
little-endian target. Two interfaces can expose the same data address.
`PyByteArray_AsString` borrows it directly. `PyObject_GetBuffer` also
installs an owner reference and records an outstanding export.

## Direct reads and writes

`ByteArrayView` follows the exported call, its inline helper and
`Py_SIZE`. A nonempty bytearray uses `ob_start`, which can point into
the allocation after deleting a prefix. An empty bytearray returns
`_PyByteArray_empty_string` without reading either data pointer.
The proof checks the inline length body against the existing translation.

`ByteArrayViewClients` connects these reads to the
[string buffer contracts](string-buffers.md). A successful read needs
a loan of the actual bytes through the trailing zero. A write needs
exclusive access and an update rule that preserves the length.
`ByteArrayViewRow` instead takes the concrete fields and byte array
directly. Its two generated client proofs establish the first unsigned
byte (zero on empty input) and the precise effect of overwriting
the first byte of a nonempty array. The latter retains the original
tail, terminator and data address.

## Acquisition and release

`ByteArrayGet` proves both entries into the get hook. A null descriptor
reaches the obsolete-argument diagnostic before reading the receiver.
For a valid descriptor the code reads the length a second time and
passes the logical address, length, writable status and original flags
to `PyBuffer_FillInfo`. A negative status returns -1. A nonnegative
status increments the signed `ob_exports` field and returns zero.

`ByteArrayHeap` describes a family of live bytearrays of a given type,
with fixed lengths and data addresses. The metadata and slot table
are separate from data access, so a client can retain permission to
modify bytes in place. The implementation profile counts all exports
of these receivers in its registry. It covers states without additional
untracked exports or internal temporary resize guards. It also assumes
that a live descriptor stays at its original address until release.

Each ticket uses that descriptor's location as its key. The registry
retains the final 40 bytes of the descriptor, which the bytearray
release hook never reads. The client gets the initial fields and a
linear ticket containing the owner's root. A second registration at
the same address would require exclusive access to a byte already in
the registry.

The signed increment needs a strict bound, even when the logical heap
places no a priori limit on the number of tickets. `BufferAddressCount`
maps an address to its quotient by four. Two locations with the same
quotient have a common byte in their descriptor suffixes, independently
of provenance or alignment. `BufferDescriptorCount` proves that
exclusive heap ownership excludes this collision. At most 2^62
descriptors fit in the address space. `BufferProviderCount` applies
this bound to each receiver and proves the count changes for exactly
one owner on insertion and removal.

`ByteArrayRegister` moves the retained reference into the ticket.
It closes the physical row after the increment. Retirement recovers
the descriptor's suffix and transfers the root back, while
`bytearray_releasebuffer` performs the matching decrement.
`ByteArrayRelease` follows the slot dispatch, descriptor clearing and
counted `Py_DECREF`. A possible final deallocation receives the
updated registry. `ByteArrayBusy` uses any active ticket to prove
that `_canresize` takes its error branch and gives the complete
runtime back before the diagnostic runs.

## Client linkage and boundary

`wp_array_acquire` covers arbitrary signed request flags with the
bad-request reporter as a service. `wp_array_get_valid` dispenses
with that service for valid requests, including writable and
metadata-bearing buffers. Both reach the translated
`PyBuffer_FillInfo`, inline owner clone and count increment.
`wp_array_release` accepts a final-deallocation service for the last
mortal root. `BufferOwner` shares the proof that a separately held
caller root excludes that branch with the immutable bytes case.

`ByteArrayClients.wp_array_stack_size` starts from the generated C
client with an 80-byte stack descriptor. It calls the generated
size helper, uses the translated get and release paths, proves the
exact logical length and restores the caller's root, handle and
runtime. It needs neither diagnostic nor deallocation services.
As elsewhere, the theorem assumes function table entries and the
physical heap representation. The release path uses the checked
unsigned immortal-bit specialization described in
[reference counts](reference-counts.md).

The `bytearrayview` generator extracts the bodies from
`Objects/bytearrayobject.c` and its headers. It checks the four field
offsets and 56-byte layout, function signatures, slot table, empty
array initializer and two diagnostic literals. Removing six disabled
assertion expansions must preserve native object code. The code
environment supplies the addresses of the global array, exception
cell and literal data. The two direct diagnostic paths take explicit
`PyErr_SetString` call obligations.

The native checks include a subclass with failing Python-level
accessors, a data start shifted by deleting a prefix, the shared
empty terminator, an in-place write observed by two live views and
resize rejection until both views have been released.
