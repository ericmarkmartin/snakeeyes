# Memoryviews and backing storage

[Four constructors](../examples/memory_views/memory_views.c) produce a
strong reference on success. The lifetime of the storage depends on
the source. The model follows CPython 3.13.15 in
`Objects/memoryobject.c`.

| Constructor | Lifetime and aliasing |
| --- | --- |
| `PyMemoryView_FromObject` | Acquire a full read-only request from the exporter or share an existing view's managed buffer. An exporter can supply writable data. |
| `PyMemoryView_FromMemory` | Expose a nonnull raw byte range. The caller supplies the lifetime and chooses read or write access. |
| `PyMemoryView_FromBuffer` | Copy the descriptor, clear its owner in the copy and reconstruct missing metadata. External storage and any supplied format string must stay valid. |
| `PyMemoryView_GetContiguous` | Return a suitable alias when possible. A read request can fall back to a private read-only copy. A write request must succeed by aliasing or raise. |

## Effects

[Runtime/MemoryViews.v](../theories/Runtime/MemoryViews.v) distinguishes
open, restricted and released views. A view can have its own shape,
strides and starting address within a group. Asking for a view of an
open memoryview registers another member without calling the original
exporter again. For ordinary exporters, acquisition can execute Python.
Failure while publishing the view releases the acquired export and
discards the provisional group while preserving the pending exception.

The relation records the requested layout and equality of items for a
successful copy. The implementation must supply the corresponding
copy operation, object allocation and cleanup effects.
`writable_alias` proves that a successful write request returns the
direct view, with a writable descriptor contiguous in the requested
order. The [generated C client](../examples/memory_views/Proof.v)
`wp_shared` makes two views and releases the temporary even when making
the second view fails. `share_success` identifies two distinct objects
in the same group before that release. Effects of a final decref are
explicit in the resulting world.

## Borrowing external storage

The [Iris contract](../theories/Iris/MemoryViews.v) returns the
external storage loan on failure. On success the caller receives a
claim associated with the managed group. The [C binding](../theories/CAPI/MemoryViews.v)
returns the original descriptor and shape, stride and suboffset arrays
immediately. The optional format string belongs to the backing loan
because the view keeps a pointer to it. The caller must supply suitable
byte and pointer access for the described layout through the storage
predicate, including any required aliasing discipline. The null base
error only needs the first field of the descriptor.

[MemoryViewStorage.v](../theories/Iris/MemoryViewStorage.v) implements
a claim with an exclusive receipt and an invariant over the backing
resource. The runtime holds a share of the authoritative member map
and each open view has a separate token. `child_releases_last` shows
that releasing a parent leaves a live child, and that returning the
last token allows recovery of the loan with the receipt. The invariant
keeps the loan under one Iris later. `register_external` and
`return_external` connect these rules to constructor postconditions.
A runtime proof must establish how each view and its exports retire.

The [native tests](../examples/memory_views/check_memory_views.py)
exercise read and write aliases, non-byte formats, scalars, a discarded
owner, copied metadata, strided and column-major copies, and a Python
buffer provider. The provider sees exactly one acquisition and release
while multiple shared views keep a bytearray from resizing.
