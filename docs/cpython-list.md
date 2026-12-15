# CPython list append and indexed reads

[wp_PyList_Append_reserved](../implementations/cpython/ListServices.v)
follows an append from the public function through the list stores, growth
calculation, memory wrapper and error recovery. The input is a valid list
with a concrete array of object pointers. The appended value may be the
list itself.

| Path | C result | Array and header | Exception indicator |
| --- | --- | --- | --- |
| Spare capacity | 0 | Same base and capacity, new item at the old length | Clear |
| Successful growth | 0 | Possibly moved array, preserved prefix, new item and larger capacity | Clear |
| Failed allocation or oversized request | −1 | Original array, size and capacity | Selected reserve `MemoryError` |

The [spare-capacity theorem](../implementations/cpython/ListAppend.v)
only needs write access to the next slot and the relevant fields. It
requires no allocator or exception service. [ListAllocated.v](../implementations/cpython/ListAllocated.v)
handles arbitrary capacities given the memory API and a continuation for
`PyErr_NoMemory`. [ListServices.v](../implementations/cpython/ListServices.v)
discharges these calls using the extracted `PyMem_Realloc` and
`PyErr_NoMemory` bodies with the same `_PyRuntime`.

## Growth and rollback

The receiver must have bit 25 of `tp_flags` set. A live reference count
provides the allocation evidence for the new item's non-null test.
`_Py_NewRef` runs before the spare-capacity check. On the fast path,
`PyList_SET_ITEM` writes the pointer, then `Py_SET_SIZE` publishes the
length. The slow path calls `_PyList_AppendTakeRefListResize`.

[ListResize.v](../implementations/cpython/ListResize.v) verifies
`list_resize` for one-element growth of a full list. For requested length
`x`, the new capacity is `4 * ((x + x / 8 + 6) / 4)` with integer division.
[ListGrowth.v](../implementations/cpython/ListGrowth.v) proves the
equivalence to the unsigned mask expression and at least three slots of
slack. Thus the branch suppressing overallocation is unreachable here.
The proof assumes the signed increment fits in `Py_ssize_t`. If the
capacity exceeds `PY_SSIZE_T_MAX / sizeof(void *)`, the implementation
skips reallocation and reports failure.

[ListRollback.v](../implementations/cpython/ListRollback.v) proves that
failure releases the temporary reference without calling the deallocator.
The proof joins the low count word and the aligned zero upper half before
the eight-byte read. A mortal count returns to its previous value. An
increment that crosses the immortal threshold sticks, as does saturation.
The theorem `rollback_matches` restores the relation to the original
logical count in every case. The [reference-count translation](reference-counts.md)
documents the checked decrement expansion and the sign-bit specialization
needed above the signed narrowing range.

## Storage and clients

[ListSlots.v](../implementations/cpython/ListSlots.v) represents an array
by its Mem-domain allocation ticket, exact pointer bytes and arbitrary
tail bytes. A null base with zero capacity is allowed.
[ListReallocApi.v](../implementations/cpython/ListReallocApi.v) applies
the [memory contract](cpython-memory.md) to show that all initialized
pointer bytes, including provenance, survive growth. It extracts just the
slot to initialize and returns a continuation that rebuilds the complete
allocation after the write.

[ListSlotArray.v](../implementations/cpython/ListSlotArray.v) lends the
initialized prefix as a `pointer_array`. The in-range
[PyList_GetItem proof](../implementations/cpython/ListGet.v) returns
the selected pointer and restores all write permissions. The caller
retains responsibility for the lifetime of the borrowed object.
The [spare](../examples/length/PairedSpare.v) and
[full](../examples/length/PairedBlock.v) client proofs use self-append
inside a dynamically dispatched length slot. A full two-item list asks
for eight slots, or 64 bytes, before the slot can publish length three.

## Scope

The `listappend` mode of the [generator](../scripts/generate-cpython-runtime)
extracts the GIL build of `Objects/listobject.c` and its inline helpers,
including the empty `ensure_shared_on_resize`. It checks the function
types and the offsets of `ob_size`, `ob_item` and `allocated` against
the pinned headers. It removes checked assertions disabled by `NDEBUG`
and represents the filename literal by an external location. Valid list
and item arguments exclude the diagnostic referencing that literal.

The remaining allocation obligation is the callback installed in the
fixed Mem-domain table, including pointer alignment, prefix preservation
and preservation of the original block on failure. The recovery theorem
starts with a clear indicator and the initialized
[exception reserve](cpython-recovery.md). Other list mutations, shrinking,
bulk extension and concurrent list access need separate proofs.
