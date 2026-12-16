# CPython wide character input

[FromWideApi](../implementations/cpython/FromWideApi.v) verifies the
control flow of CPython 3.13.15's `PyUnicode_FromWideChar` from
`Objects/unicodeobject.c` on the signed 32-bit `wchar_t` target.
Both entry points return the source bytes to the caller, including
the sentinel when the size is `-1`.

| Theorem | Translation | Inputs |
| --- | --- | --- |
| `wp_PyUnicode_FromWideChar` | CPython signed loads and casts | Nonnegative signed units, including values above U+10FFFF |
| `wp_snakeeyes_from_wide_words` | Checked unsigned loads at two sites | The complete [from_api](../theories/CAPI/WideText.v) domain, including negative units |

The size contract admits a counted non-NULL source or a sequence
terminated at its first zero for size `-1`. NULL with size zero returns
the shared empty string. Other NULL sizes reach the internal error at
`Objects/unicodeobject.c` line 2012. For a non-NULL source the proofs
exclude negative sizes other than `-1`.

## Scanning and construction

[FromWideScan](../implementations/cpython/FromWideScan.v) proves the
extracted `find_maxchar_surrogates` loop. Its pointer limit can be
exactly one past the allocation. A fractional loan of the original
nonempty range witnesses liveness at the final comparison without
dereferencing the limit. Explicit-size inputs require no trailing word.
The first invalid unit terminates the loop, even when a second invalid
unit follows it. Surrogate units remain individual code points on this
target and the pair counter stays zero.

The empty and one-unit Latin-1 shortcuts use CPython's actual cache
helpers. [FromWideEdges](../implementations/cpython/FromWideEdges.v)
exposes the precise Latin-1 address and an independent first-invalid
unit result for [the generated client](../examples/wide_text/wide_text.c).

For every remaining valid input, the maximum selects the compact
header and element width. [FromWideNew](../implementations/cpython/FromWideNew.v)
links the actual `PyUnicode_New`, the allocation size check and
`PyObject_Malloc` dispatch. On success the initializer lends its header
and writable payload, with a canonical zero already in the final cell.
The two narrowing loops write each group of four and then its scalar
remainder. The four-byte branch uses the [memcpy model](../implementations/cpython/MemCopyModel.v).
The allocation bound justifies the signed multiplication by four before
conversion to `size_t`. [UnicodeResult](../implementations/cpython/UnicodeResult.v)
proves that the extracted `unicode_result` returns this same object.
Its cache replacement and decrement branches are unreachable for
inputs that passed the earlier shortcuts.

[FromWideRoundtrip](../implementations/cpython/FromWideRoundtrip.v)
uses the signed-load translation and the generated clients in both
directions. Starting from any valid noncached input, it constructs an
object and feeds it to `PyUnicode_AsWideChar` first for the capacity and
then for the copy. The second call returns the original code point
count and writes exactly the input plus a terminator. This includes
counted zeros, lone surrogates and every storage width. The proof keeps
the new object count, incremented type count and allocation ticket.
Allocation failure preserves the type count and the untouched destination.

## Implementation boundary

[FromWideLinked](../implementations/cpython/FromWideLinked.v) derives
the full generated client contract from the unsigned-load version and
its services. The cache must identify the static strings and grant the
new logical root. [CachedText](../implementations/cpython/CachedText.v)
provides the corresponding saturated-count rule. The allocation
callback, disabled object tracer and no-memory handling are external
premises. [FromWidePublication](../implementations/cpython/FromWidePublication.v)
requires the representation to publish the initialized physical row
and transfer ownership, or record the pending allocation failure.

[FromWideDiagnostics](../implementations/cpython/FromWideDiagnostics.v)
links `_PyErr_BadInternalCall` to the thread and site-specific installer.
The range error uses a checked fixed-arity call shape. Its external
cursor adapter supplies two unsigned 32-bit arguments to the verified
`PyErr_FormatV` and `_PyErr_FormatV` workers. The second source argument
is a positive signed constant with the same representation.
[FromWideFormat](../implementations/cpython/FromWideFormat.v) proves the
literal parses, the argument projection and the exact successful
message, including the unsigned rendering of a negative word. The
formatting, exception services and interpretation of the resulting
error still come from the runtime model. No native variadic stack
implementation is verified.

The `fromwide` mode of [the generator](../scripts/generate-cpython-runtime)
checks declarations and layout, retains both literals as external
symbols, projects the kind bit-field through the shared verified
accessor and removes release-mode no-ops. It disambiguates duplicate
macro locals and separates scalar stores from the two pointer increments.
The exported implementation and scanner retain their original signed
loads. Caesium's integer cast rule requires a representable result.
The additional `snakeeyes_from_wide_words` and
`snakeeyes_find_maxchar_words` functions read the corresponding
unsigned type only in the cache guard and scanner.
[FromWideWord](../implementations/cpython/FromWideWord.v) proves the
byte interpretation for all signed inputs. The generator compares
optimized object files for the checked adaptations on the pinned target.
This is a compiler regression check. The Rocq proofs concern the
generated Caesium functions and their specified dependencies.
