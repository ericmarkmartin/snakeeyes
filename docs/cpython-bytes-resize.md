# First growth of CPython's temporary bytes writer

`BytesResize.wp__PyBytesWriter_Resize` verifies the first expansion of
the [bytes writer](cpython-bytes-writer.md) in CPython 3.13.15.
It starts with the 512-byte stack buffer selected, bytearray and
overallocation disabled, and any initialized prefix from 0 through
512 bytes. The requested capacity is strictly greater than 512 and
fits in `Py_ssize_t`. The caller retains the minimum-size field.

## Successful growth

The extracted `_PyBytesWriter_GetSize` first calls
`_PyBytesWriter_AsString` to locate the original buffer. Pointer
subtraction recovers the number of initialized bytes. A cursor one
past the small array is valid when the whole array was initialized.

The writer calls `PyBytes_FromStringAndSize(NULL, capacity)`.
`growth_request` specifies the call at this boundary. A successful
result provides the writable payload, bounds for the 40-byte bytes
header, full ownership of its type pointer and a continuation for
the rest of the object. The destination may contain arbitrary old
bytes. If the prefix is nonempty, the writer gets its address via
the extracted `PyBytes_AS_STRING` and copies exactly that prefix
using the project's `memcpy` model. An empty prefix takes the branch
without a copy.

After the copy the writer clears the small-buffer flag, records the
new capacity and calls `_PyBytesWriter_AsString` again. Its new cursor
points just past the copied prefix. The postcondition returns the
old stack bytes and separates the initialized part of the heap
buffer from the unused suffix.

## Allocation and cleanup

`BytesResizeService.wp_writer_storage` starts at
`_PyBytesWriter_Alloc` after initialization and covers every
nonnegative signed request. It handles the embedded array through
512 bytes and first growth above that limit. The latter always
starts with an empty prefix.

* On failure `_Resize` stores the null allocation result and calls
  `_PyBytesWriter_Dealloc`. Both null representations are supported.
  `_Prepare` still updates the minimum size after the null return.
  The UTF-8 cache writer can safely deallocate the writer a second
  time. Neither call decrements a reference.
* A successful growth lends the requested bytes to the encoder.
  `WriterPrivate owner t` retains the exact type pointer and full
  ownership of its field while the cache writer borrows the output.
  The older `WriterBytes owner` path accepts a fractional proof of the
  type field for a borrowed object.
* On close, the initialized prefix and unused suffix rejoin. The
  extracted deallocator clears the buffer pointer first.
  `growth_release` then requires a proof of `Py_DECREF` with the
  object's type field and the full payload available. This is where
  the allocator can recover its object and reference. The private
  stack slot stays framed across that call.

[The constructor proof](cpython-bytes-new.md) supplies the creation
WP and reassembles the private record for release. [Last-reference dispatch](cpython-object-drop.md)
supplies the release WP for a saturated bytes class with the base
destructor and object-domain free slot. Growing an already heap-backed
writer, bytearray mode and overallocating requests remain outside the
resize theorem.

## Extraction

The `bytesresize` mode takes the three functions from
`Objects/bytesobject.c`. It checks field types and offsets, and
checks each function signature against both translation units.
The generator names the anonymous writer and removes ten disabled
assertions, then compares optimized object code. RefinedC warns
about the relative evaluation order of the start call and the
position load in the final addition. Caesium reads the position
first. The proof frames the saved position across the start call,
whose accessed fields and result are specified independently of it.
This observation concerns that expression on the pinned target.
