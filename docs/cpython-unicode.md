# CPython UTF-8 constructors

The [unicodefrom extraction](../scripts/generate-cpython-runtime) takes
five functions from CPython 3.13.15 in `Objects/unicodeobject.c`.
It checks the declarations against the compiled C types, including
`size_t`, the error-handler enum, the two exception globals and the
members used to reach the empty string in `_PyRuntime`. The generated
code refers to external addresses for the three diagnostic literals.

## One decoder for four entry points

[UnicodeDecode](../implementations/cpython/UnicodeDecode.v) proves that
`PyUnicode_DecodeUTF8Stateful` inserts `_Py_ERROR_UNKNOWN` as a four-byte
unsigned zero and forwards both optional pointers to `unicode_decode_utf8`.
`PyUnicode_DecodeUTF8` supplies NULL for the consumed count.
[UnicodeWorker](../implementations/cpython/UnicodeWorker.v) expresses the
remaining worker obligation using the stateful decoder model. The worker
must implement the parse, handler effects, count updates, result ownership
and exception state specified there.

[UTF8Parse](../theories/Runtime/UTF8Parse.v) proves that a successful
complete parse of nonnegative inputs consumes everything and yields valid
text whose shortest UTF-8 encoding is exactly the original input. The
proof checks the second octet at the shortest-form, surrogate and
upper-limit boundaries. Together with
[UTF8Roundtrip](../theories/Runtime/UTF8Roundtrip.v) this gives an
equivalence for complete parses.

The theorem `final_utf8_call` uses that equivalence when the caller omits
the consumed pointer. It derives the ordinary UTF-8 codec law from
the stateful law under compatible text views, error-handler evidence
and effects. The `shared_decoder` construction supplies a compatible
profile. Malformed input can still produce a value if the actual error
handler permits recovery. A counted request has different behavior.
For example, [UnicodeClients](../implementations/cpython/UnicodeClients.v)
links the generated prefix client for bytes `41 f0 9f` to the extracted
stateful entry. On success it reports the leading A and a count of one,
leaving the incomplete scalar for the next call.

## Constructors and lengths

[UnicodeSized](../implementations/cpython/UnicodeSized.v) checks the
signed length before checking the pointer in `PyUnicode_FromStringAndSize`.
The ordinary initialized-buffer contract allows embedded NULs.
A non-NULL pointer goes through the stateful decoder even for zero length.
For `(NULL, 0)`, [UnicodeEmpty](../implementations/cpython/UnicodeEmpty.v)
follows all seven member selections to the singleton at byte offset
35328. [UnicodeSingleton](../implementations/cpython/UnicodeSingleton.v)
issues an owned root from an existing live object and a share of its
saturated count without incrementing a physical word.

[UnicodeString](../implementations/cpython/UnicodeString.v) proves the
unsigned comparison and signed cast in `PyUnicode_FromString`.
[UnicodeInput](../implementations/cpython/UnicodeInput.v) proves that a
terminated input fits `size_t`. The implementation still checks
`PY_SSIZE_T_MAX`. The external `strlen` contract preserves that input
and returns its exact byte count. The proof loans the prefix to the
decoder and restores the caller's original terminator on both outcomes.
[UnicodeApi](../implementations/cpython/UnicodeApi.v) connects these
proofs to the existing codec specifications. A bounded call needs no
overflow premise, including every diagnostic literal below.

## Errors and reentry

[UnicodeSizeError](../implementations/cpython/UnicodeSizeError.v) links
the generated sized constructor to the two SystemError diagnostics for
negative size and positive size with NULL input. The negative-size route
also covers a NULL pointer and wins before the pointer check.
[UnicodeDiagnostic](../implementations/cpython/UnicodeDiagnostic.v)
uses the actual `PyErr_SetString`, thread lookup, `_PyErr_SetString` and
`PyUnicode_FromString` bodies for these fixed literals. It takes a
reversible loan of the global class cell, class handle and literal,
and restores them in the world that results from the call. The setter
requires the exception class to remain valid if decoding succeeds. The
message test, object installation and temporary release remain services.

[UnicodeOverflow](../implementations/cpython/UnicodeOverflow.v) handles
the unbounded constructor's overflow route through the same functions.
The nested constructor sees the fixed string `input too long`, so it
cannot take the overflow route again. The model must admit the setter's
resulting exception and world as a failed decode of the oversize input.
The setter can fail while constructing its own message. The native
[codec checks](../examples/codecs/check_codecs.py) cover representative
UTF-8 boundaries, partial input, both empty paths and both sized errors.
They do not attempt an allocation beyond the signed size limit.
