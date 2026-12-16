# Bytearray allocation and destruction

`ByteArrayNewClient.wp_client_sized_array` proves the generated C
client's `sized_input_spec` for `CopyBytes ByteArray`. It links to
the pinned CPython 3.13.15 `PyByteArray_FromStringAndSize`,
[`_PyObject_New`](cpython-object-new.md), `Py_SET_SIZE` and both
allocator dispatchers. The two allocator tables can carry distinct
callbacks and allocation tickets.

## Construction

* Negative sizes, including the smallest signed integer, select the
  SystemError call. The maximum signed size calls
  `PyErr_NoMemory` before reading the input. The two call obligations
  appear directly in `ByteArrayNewGuard`.
* All other inputs allocate a new 56-byte object, even at length zero.
  The header receives the type and reference count before any
  payload allocation.
* An empty array gets null base and start fields and zero capacity.
  A nonempty array gets a separate `PyMem_Malloc(n + 1)` block.
  The guard proves the signed addition fits, and the cast preserves
  its unsigned value. A non-null source contributes exactly `n`
  bytes through the memcpy model. Embedded zeros do not end the copy.
  For a null source the proof retains arbitrary payload bytes.
  Both cases write the terminator at offset `n`.
* `ByteArrayNewHeader.wp_PyByteArray_FromStringAndSize` covers copied
  and uninitialized storage and returns the source permission.
  `ByteArrayNewRow.array_row` keeps the complete base block, its
  ticket and the logical start, capacity, size and zero export count.
  This is the initial representation. Later operations may move the
  [logical start](cpython-bytearray.md).

The client theorem uses a registry that supplies the type size, type
count, tracer state and failure services. On success the registry takes
the completed object and buffer, names its new root and establishes the
model's copy effect and contents. The error obligations cover reporting
and partial cleanup. The allocator callbacks, registry updates, global
addresses and diagnostic data remain external.

## Destruction

`ByteArrayDealloc.wp_bytearray_dealloc` verifies the extracted
destructor. Its positive-export branch hands control to the supplied
`PyErr_SetString` and `PyErr_Print` calls, then requires current
buffer and type fields after reentry. It reads the base pointer before
deciding whether to call `PyMem_Free`, and reads `tp_free` after
that callback.

For a completed row, `ByteArrayNewRelease.wp_release_new_array`
follows the final reference through `Py_DECREF`, the signed immortal
test at count one, `_Py_Dealloc` with tracing disabled, the destructor
and the type's free slot. It recovers both exact allocation tickets,
including the terminator for nonempty rows, and invokes the matching
free services. Zero exports are proved from the constructor's store.

The second allocation can fail before the constructor writes
`ob_exports`. The destructor reads that field, so ordinary ownership
of uninitialized memory cannot justify this path. The general client
theorem exposes `ByteArrayNewResults.array_unwind` for the partial
object with the failed allocation pointer. The destructor proof
requires a readable signed value. The successful construction and
release proof does not infer one from raw storage.

## Extraction and testing

The `bytearraynew` mode checks the layouts, type initializer,
diagnostics and signatures against the pinned C implementation. The
source's single character literal `'\0'` is translated as integer
`0`. The generator checks its type and value and compares compiled
machine code across the substitution. It also projects both diagnostic
strings into explicit globals.

The native codec tests check fresh mutable copies, empty inputs,
embedded zeros, the two extreme signed sizes and a null source at
positive lengths. The latter buffers are filled through a writable
view before inspecting their contents.
