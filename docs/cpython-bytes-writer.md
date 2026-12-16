# CPython's temporary bytes writer

The [UTF-8 cache writer](cpython-utf8-fill.md) creates a
`_PyBytesWriter` on the stack. The extracted functions in
`BytesWriterCode` manage the scratch array used by the encoder.
The proofs target CPython 3.13.15 with the GIL and assertions disabled.

## Proven operations

* `wp__PyBytesWriter_Init` clears the 36-byte prefix via `memset`.
  The first eight zero bytes represent a null buffer pointer. The
  512-byte array and four bytes of tail padding can contain arbitrary
  old data.
* `wp__PyBytesWriter_Alloc` sets the small-buffer flag, writes the
  array capacity and calls `_PyBytesWriter_Prepare` with its address.
  It transfers the rest of the physical writer back to the caller
  before any resize or error action.
* `wp__PyBytesWriter_Prepare` handles every branch for a nonnegative
  request and a valid pair of counters. A zero request just returns
  the old cursor. A positive request checks the signed overflow bound
  before adding the sizes. On overflow it reports the error and then
  drops the writer. If the new minimum exceeds the capacity, it
  invokes the resize service. Even a null result is followed by the
  store of the new minimum. The postcondition preserves the actual
  return value in either case.
* `wp__PyBytesWriter_Dealloc` follows the expanded `Py_CLEAR`. It leaves
  both null representations alone. A non-null buffer is detached
  before `Py_DECREF`. The release continuation receives the writable
  null field, so any change it makes can survive the call.

The general theorems specify resize, memory-error reporting and release
through separate WPs. `BytesWriter.wp_writer_initial` and
`wp_writer_buffer` need only function entries for requests from zero to
512 bytes inclusive. The latter lends exactly the requested prefix.
The encoder returns its populated portion and any unused bytes. The
continuation then supplies both the output loan and the cleanup proof
expected by the cache writer. The full stack slot is restored on
cleanup, including padding. The [one-byte Unicode encoder](cpython-latin1-encoder.md)
uses this path for up to 256 characters. No branch in this specialization invokes
resize or decrements a buffer reference. The [first growth proof](cpython-bytes-resize.md)
continues from the resize call when the array is too small.

## Extraction and library models

The generator's `byteswriter` mode reads `Objects/bytesobject.c`,
extracts the writer declaration and checks all field types and offsets
against the actual headers. It also checks each function type in both
translation units. The projected source names the anonymous struct,
expands the checked `offsetof` to 36, supplies `PyObject *` for the
two inferred types in `Py_CLEAR` and removes disabled assertions. The
generator checks each substitution count and compares optimized
object code before passing the result to RefinedC. The Rocq output
also preserves the original preprocessed function bodies for review.

`MemSetModel` defines a Caesium library loop and proves its byte stores
for casts defined in Caesium. `wp_zero_block` supplies the existing
zeroing contract used by CPython allocation proofs. The model shares
byte addressing and increment lemmas with the copy loop. Neither
model verifies a particular platform libc implementation.
