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

## Worker paths through the ASCII scan

The `unicodeworker` mode translates the full definition of
`unicode_decode_utf8`, including its writer loop and both error exits.
Generation preserves the Unicode kind and error-handler enums and the
writer declaration from the preprocessed source, checks the accessed
writer fields and checks the signatures of all nineteen helper calls.
It replaces five string literals by external addresses, erases the
checked release-build assertion and spells out two implicit pointer
truth tests inside `&&` and `||`. For those two tests generation checks
that the optimized native object is unchanged, with the static function
retained via its address.

[UTF8Frame](../implementations/cpython/UTF8Frame.v) frames out the
untouched writer storage. [UTF8Start](../implementations/cpython/UTF8Start.v)
proves that the zero-size branch never reads the input. The
[one-octet branch](../implementations/cpython/UTF8Single.v) tests the
unsigned byte against 128 and reads it again after the optional
count write. These paths call `unicode_get_empty` or `get_latin1_char`.
The helper calls have explicit continuations. An omitted consumed
pointer needs no backing storage. A supplied slot can initially contain
arbitrary bytes of the right layout, as shown in
[UTF8Count](../implementations/cpython/UTF8Count.v).

[UTF8Full](../implementations/cpython/UTF8Full.v) proves the caller side
of the three remaining fast-path calls for longer inputs.
`wp_utf8_no_memory` returns NULL and preserves the count if
`PyUnicode_New(size, 127)` fails. This failure path covers a non-ASCII
single octet as well. On success the proof passes the new object to
`PyUnicode_DATA` and its result to `ascii_decode`.
[UTF8Scan](../implementations/cpython/UTF8Scan.v) accepts any prefix
length from zero to the full input size and verifies pointer arithmetic
and the comparison with the one-past-end pointer. The original input
allocation witnesses liveness. A full copy returns the allocated object
and writes the exact consumed size if requested.

The scan helper still needs its own proof. Its native word loop forms
`_p + 8` when testing for enough remaining bytes. A trailing fragment
shorter than eight bytes gives no guarantee that this address is within
the allocation or one past it. The caller proof only computes offsets
through the end of the input. A partial scan reaches the translated
writer branch, whose decoding loop and error handling remain outside
these fast-path proofs. The full abstract worker contract remains
available for callers needing those paths.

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
