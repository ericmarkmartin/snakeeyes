# Filling CPython's UTF-8 cache

The [UTF-8 view proof](cpython-utf8-view.md) tests the cache twice on
the slow path. `UTF8Fill.wp_unicode_fill_utf8` verifies the extracted
function called when both tests find a null pointer. It takes the
actual object header, borrows the width, data address and code-point
count, and creates the 552-byte scratch writer in its own stack frame.
The three switch arms pass the writer, receiver, source address,
count, strict error mode and a null error string to the corresponding
one-, two- or four-byte encoder.

## From an end pointer to a borrowed cache

On success the encoder supplies the end pointer and ownership of a
byte sequence in one of two places.

* `WriterSmall` selects the embedded 512-byte buffer at writer offset
  36.
* `WriterBytes` follows the buffer pointer and calls the actual
  `PyBytes_AS_STRING` to get the data address at object offset 32.
  Its proof uses the live bytes header and the 40-byte layout bound.
  The `WriterPrivate` variant follows the same pointer and preserves
  full ownership of the type field for subsequent release.

The general encoder contract supplies access to the output bytes.
The encoder still has to justify its own writes within the selected
buffer. In both cases the start and end belong to the same live allocation.
The end may be one past the output. `UCS4Span.wp_unit_distance_at`
proves the pointer subtraction, including the case of an empty
sequence. Liveness in that case comes from the writer or bytes
object. The encoder's length bound leaves room in signed
`Py_ssize_t` for the added zero.

The implementation requests exactly `len + 1` bytes in the memory
domain, copies `len` bytes using the project's `memcpy` model, writes
the trailing zero and runs the extracted length and pointer setters
in that order. Only then does it drop the writer. `published_cache`
ties the two fields to the allocation ticket and all the bytes,
including the zero. Their length can differ from the input's
code-point count. The read loan exposes a fraction of the bytes to
the C caller and restores the ticket and cache record on close.

If the encoder returns null, the implementation drops the writer and
returns `-1`. If allocation fails, it drops the writer, reports the
memory error and returns `-1`. Both cases pass through the outer API's
null result and optional size output of `-1`.

## Using the theorems

* `UTF8FillApi.wp_client_utf8_fill` and `wp_client_utf8_size_fill`
  connect both generated Limited API clients to the extracted code.
  `fill_protocol` handles the empty cache through the width-specific
  encoder WP in `UTF8FillProfile.writer_call`. The same protocol
  reuses the existing cached and wrong-receiver paths.
* `UTF8FillClients.wp_client_utf8_cold_repeat` works directly over the
  physical fields for a non-reentrant encoder with known output. If
  the first client call succeeds, a second call with a null size
  pointer returns the identical address and bytes. This proof needs
  only one encoder call and one opportunity to report allocation
  failure. On failure it returns the original empty cache record.

The general proof requires the encoder to account for source reads,
error handling and changes in the abstract state. It must leave the
writer safe to drop on every return, including error returns. On
success the runtime must still supply the empty writable cache
fields before installation and justify the abstract cache update
from the new physical record. This excludes an unaccounted reentrant
cache installation. Allocation, writer cleanup and memory-error
reporting have separate contracts. The [bytes writer proof](cpython-bytes-writer.md)
discharges scratch setup and cleanup for requests up to 512 bytes.
[First growth](cpython-bytes-resize.md) covers larger initial requests
through a private temporary bytes object. The [one-byte encoder](cpython-latin1-encoder.md)
connects both paths to the generated clients.
Compact ASCII uses inline storage and never enters this function.

There is an important size boundary in the pinned encoder sources.
They can reject input larger than `PY_SSIZE_T_MAX / max_char_size`
before `_PyBytesWriter_Init`. The caller still invokes
`_PyBytesWriter_Dealloc` on a null return. This proof provides no
initialization argument for that path. Input bounds that exclude it
use maximum expansion factors 2, 3 and 4 for the respective widths.

## Extraction boundary

The `utf8fill` mode takes the body from CPython 3.13.15
`Objects/unicodeobject.c` and the bytes accessor from its headers.
It checks the writer and bytes layouts, error enumeration, storage
widths and function types. The one kind bitfield read is projected
through the existing checked byte accessor. The generator names the
writer struct, removes disabled assertions, spells the terminating
zero as an integer and moves the unreachable switch default to the
end for RefinedC. It checks the unique default and three terminating
breaks and compares native code with the projected kind read expanded
back to its original expression. The Rocq proof covers only the
three legal widths and needs no contract for the unreachable call.
