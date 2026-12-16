# CPython wide character exports

[WideCharApi](../implementations/cpython/WideCharApi.v) proves
`wp_PyUnicode_AsWideChar` and
[WideCharCopyApi](../implementations/cpython/WideCharCopyApi.v) proves
`wp_PyUnicode_AsWideCharString`. Both establish the existing
[wide text contracts](wide-text.md) for the translated CPython 3.13.15
functions in `Objects/unicodeobject.c`. The target uses a signed 32-bit
`wchar_t`. Each code point takes one element, including a surrogate.

## Caller storage

The first export checks for a NULL receiver before reading its type.
A type loan suffices to reject non-Unicode objects. Only the Unicode
path requires the payload. [WideCharValidate](../implementations/cpython/WideCharValidate.v)
restores the receiver before any diagnostic call.

For a source of length `n`, a NULL destination returns `n + 1` even
with negative capacity. For a live destination and nonnegative capacity
`k`, the result is `min(k, n)`. The worker takes a prefix
of the terminated source of length `min(k, n + 1)` and writes that prefix. The rest of the destination is
unchanged. Exact fit leaves no room for the sentinel.
[WideCharKnown](../implementations/cpython/WideCharKnown.v) proves that
the result of a generated client's query can be passed directly to a
second generated call. That call copies the terminator and returns `n`.
This theorem requires a physical Unicode row and no diagnostic service.

[WideCharRow](../implementations/cpython/WideCharRow.v) requires
`n < PY_SSIZE_T_MAX` for the signed addition and a readable canonical
representation of all units, including the zero at index `n`. This
captures the exact bytes copied from a four-byte payload and the lack
of pointer provenance on widening casts. The row includes entry points
for the applicable helpers, the length field and the header state and
data-pointer fields. Compact and indirect data use the existing
[PyUnicode_DATA proof](../implementations/cpython/UnicodeData.v).

[WideCharWorker](../implementations/cpython/WideCharWorker.v) proves
the static copy helper. It widens one- and two-byte input in two loops.
The last failed condition decrements the local count from zero to
minus one. It never reads either buffer at the final cursor. The
four-byte branch calls the separate [memcpy model](../implementations/cpython/MemCopyModel.v).
For valid code points the signed and unsigned canonical encodings
coincide.

[WideCharRoundtrip](../implementations/cpython/WideCharRoundtrip.v)
obtains the complete physical row from a generated stateful UTF-8
decoder client on ASCII inputs of at least two bytes. The scanner fills
the payload and the translated `PyUnicode_New` writes the canonical
trailing zero. The proof queries and then copies the resulting object,
retaining the ticket, count, type, flags and padding. Allocation failure
leaves the destination unchanged. This composition uses the scanner's
[address bounds](cpython-unicode.md), the constructor services and space
for the full terminated output. The calls are sequenced as nested WPs.

## Owned copies and errors

The allocating export checks whether `n + 1` exceeds
`PY_SSIZE_T_MAX / 4` before the multiplication. The check and allocation
share the [four-byte request proof](../implementations/cpython/UCS4Request.v)
with the UCS4 worker. Overflow skips the allocator. Overflow and
allocation failure both invoke `PyErr_NoMemory` and return NULL.

On a successful return the caller receives the PyMem release ticket and
all `4 * (n + 1)` bytes. With a length slot the function writes `n`
even for an embedded zero. Without a slot, it compares the first-zero
index to `n`. On a mismatch it frees the allocation before calling
`PyErr_SetString(PyExc_ValueError, "embedded null character")` and
returning NULL. The abstract `allocate` and `discard` transitions are
recorded even on this error path. [Wcslen](../implementations/cpython/Wcslen.v)
proves a separate Caesium library model of `wcslen` by walking signed
four-byte units up to the first zero.

[WideCharClients](../implementations/cpython/WideCharClients.v) links
both generated client wrappers. The allocating theorem uses the
translated `PyMem_Malloc` and `PyMem_Free` with one fixed allocator
table. The domain callbacks, world updates, type and payload loans,
and exception effects are explicit premises.
[WideCharDiagnostics](../implementations/cpython/WideCharDiagnostics.v)
adapts the CPython implementations of `_PyErr_BadInternalCall`,
`PyErr_BadArgument`, `PyErr_NoMemory` and `PyErr_SetString` to those
exception premises. The adapters retain their thread, literal,
allocator or reserve, message construction, normalization and abstract
error-relation requirements. The class of the resulting exception
may depend on whether building its message succeeded.

## Translation boundary

The `widechar` mode of [the generator](../scripts/generate-cpython-runtime)
checks both signatures and layouts, including the four-byte
`wchar_t`, code unit types and the length and state offsets in
`PyASCIIObject`. It checks the two filename sites at lines 3236 and
3278 and the embedded-zero literal, exposed as linked symbols. The
generated file retains the preprocessed bodies in a comment.

The translation gives the ASCII header a stable tag, replaces the two
kind comparisons by tests of mask 28 in its first state byte and
removes disabled assertions. [WideCharHeader](../implementations/cpython/WideCharHeader.v)
proves the mask arithmetic and reads the length and state fields.
The narrow loops use distinct cursor names and separate the condition,
decrement, copy and two increments. The generator checks the exact
rewrite sites and compares native object code for the loop and header
changes. These checks concern the pinned compiler and target ABI.
The proofs cover the resulting Caesium functions. They do not establish
general C translation correctness or verify libc's own routines.

RefinedC warns about evaluation order in the comparison involving
`wcslen(buffer)`. The generated code calls the library before loading
the other operand, the independent local `buflen`. The library contract
gives it only the buffer loan. [Native checks](../examples/wide_text/check_wide_text.py)
exercise both exports for all widths, signed query extremes, exact and
spare capacities, embedded zeros including a final payload zero, lone
surrogates, non-text and NULL receivers.
