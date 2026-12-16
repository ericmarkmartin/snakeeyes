# CPython UTF-8 views

`UTF8ViewApi.wp_PyUnicode_AsUTF8AndSize` establishes the
[borrowed buffer contract](string-buffers.md) for the extracted CPython
3.13.15 implementation. `UTF8ViewClients` uses it in the two generated
Limited API clients `client_utf8` and `client_utf8_size`. The separate
`wp_PyUnicode_AsUTF8` proof covers the full C API wrapper which passes
a null size pointer.

## How the address is chosen

On this pinned 64-bit build the state byte is at offset 32. The
short-circuit test reads bit 6 (ASCII) and, only if set, bit 5 (compact).
A true result selects the 40-byte header and the signed length at offset
16. Its first payload byte is at offset 40. In all other cases the
implementation gets the UTF-8 pointer at offset 48 and, if needed, its
byte length at offset 40. This includes noncompact ASCII, where testing
the ASCII bit alone would select the wrong address. The two layouts
overlap, so the proof exposes only the fields for the selected case.

The `utf8view` generator mode extracts the tests, accessors, setters,
`unicode_ensure_utf8` and both API functions from `Objects/unicodeobject.c`
and the preprocessed headers. It checks declarations against the pinned
translation unit, checks field offsets and lengths, names the anonymous
records and strips disabled assertions. The left operand of
`PyUnicode_IS_COMPACT_ASCII` reads an unsupported bitfield. The generator
checks its exact expression against the entire `PyUnicode_IS_ASCII`
body and replaces this one operand with the accessor call. The native
object-code comparison expands that call back to its checked expression
and includes both actual flag bodies. The proof separately links both
calls to the byte projections from `UnicodeDataCode`. Their generator
checks both bits on all 256 state-byte values. The generated Rocq file
retains the original preprocessed definitions for review.

## Which resources cross the calls

`UTF8ViewWarm.view_kept` carries the metadata, the actual terminated
byte sequence and a continuation to restore the enclosing row. Lending
half of the available byte share gives the caller a strict fraction.
This works for the empty string and embedded zero bytes. The extra zero
is available to the reader but excluded from the size.

* `wp_client_utf8_cached` reads an external cache directly. It accepts
  a byte count different from the number of source code points.
  `wp_cached_utf8_size` proves repeated reads of a known cache through
  the generic client contract, restoring the same metadata and share.
* `wp_allocated_ascii_then_utf8` sequences two generated clients.
  For an ASCII input of at least two bytes, the stateful decoder supplies
  the payload and `PyUnicode_New` supplies the trailing zero.
  The second client borrows that same inline storage. Neither a writable
  external cache nor an encoder call is required. On allocation failure
  the second client's size slot stays untouched. The shared
  `ASCIIConsumer` proof also feeds the [UCS-4](cpython-ucs4.md) and
  [wide-character](cpython-widechar.md) round trips.
* `wp_client_utf8_wrong` takes the failing feature test through
  `PyErr_BadArgument`, its literal and the internal setter. It leaves the
  error effect and the supplied size slot written with `-1`, even if
  constructing the diagnostic itself fails. The premises describe the
  literal, class lookup, thread and exception operations used on this
  path. No writer or cache access is required.

## Remaining implementation obligations

The general theorem takes `view_protocol`. The runtime must lend the
actual receiver type and flags for the payload test. For a non-string
it must provide the diagnostic action. For a cached value it must show
the stored location and bytes. An uncached string must expose the null
cache pointer and zero length and justify the `unicode_fill_utf8` call.
The [cache writer proof](cpython-utf8-fill.md) discharges that call
from width-specific encoder and memory services. `view_filled`
spells out that call's result, including the physical
terminated cache, publication and encoding relation on success, or a
pending exception on failure. The encoding relation permits an implicit
handler installed by the program. An already cached replacement is
returned without consulting the current handler.

The proof of `unicode_ensure_utf8` takes both null checks in the GIL build.
There is no intervening operation between those reads. The proof makes
no claim about free-threaded cache publication. It also requires a live
receiver because the pinned entry point reads its type before any null
check. The size slot, when present, is a separate writable `Py_ssize_t`.
