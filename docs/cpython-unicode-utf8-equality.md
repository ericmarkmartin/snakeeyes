# CPython UTF-8 equality

The `unicodeutf8eq` generator extracts the bodies of
`PyUnicode_EqualToUTF8`, `PyUnicode_EqualToUTF8AndSize` and
`Py_UNICODE_IS_SURROGATE` from the pinned 3.13.15 sources.
It checks the declarations of all callees and the widths of
`Py_UCS1`, `Py_UCS2`, `Py_UCS4` and `size_t` against the pinned
headers. It renames two block-local variables named `len` and
uses the shared checked projection of `PyUnicode_KIND`. Each
change is checked for identical native object code before
translation. The original preprocessed bodies remain in the
generated file for comparison. The translator warns about calls
in short-circuit expressions. The proofs evaluate the calls only
on the branches that select them.

## Direct byte paths

`UnicodeEqualFast.wps_ue_ascii` and `wps_ue_cached` prove the two
early returns of the sized routine from their actual generated
blocks. Both instantiate `UnicodeEqualDirect.wps_ue_direct`.
A length mismatch yields zero without evaluating the data
accessor or calling `memcmp`. Equal lengths lend exactly those
bytes to the [shared memory model](cpython-unicode-compare.md)
through its sign contract. The comparison permits interior
zeros and needs neither input to be a valid UTF-8 sequence.

The direct branch reads the one-byte payload after a positive
ASCII flag test. The cached branch uses the extracted
`PyUnicode_UTF8` and `PyUnicode_UTF8_LENGTH` accessors. Its
physical cache may have a different length from the number
of Unicode code points. A read fraction of the state byte
retained across the cache loan identifies the original metadata
when each getter returns. The shared frame lemmas expose actual
argument and local cells, including both short-lived lengths.

## Complete paths without scanning

`UnicodeEqualClients.wp_client_equal_size_quick` and
`wp_client_equal_utf8_quick` link the generated clients and
extracted routines through every path that avoids the scalar
loop. This includes all ASCII layouts, all warm caches and
the two early rejections on a cold non-ASCII layout. CPython
accepts a candidate for scanning only when the byte count exceeds
the Python length and its unsigned quotient by four is at most
the Python length. The proof uses the exact rounded quotient.
It proves that a sequence rejected by the second check is too
long for the UTF-8 encoding. No callback or scanner contract is
needed for these theorems.

The wrapper uses the explicit `CStringModel.strlen_body` and
passes only the prefix before the terminating byte to the sized
routine. Its length must fit `Py_ssize_t` for the signed cast.
The sized proof requires an exact nonnegative signed length.
Both clients preserve the source, cache and input memory, with
fractions allowing readable ranges to overlap.

`UnicodeEqualSame.wp_client_equal_same` specializes this link to
a source whose scalar values equal the input bytes and whose
cache, if present, contains those same bytes. On an ASCII layout
the answer is always 1. On a non-ASCII layout it is 0 with a
cold cache and 1 with a warm cache. This gives the linked result
behind the [private mutation tests](cpython-unicode-ascii.md)
for each initial storage class. It starts with the physical row
and cache state at the comparison.

## Scalar comparisons

The scanner checks each code point with one to four byte
comparisons. `UnicodeEqualEncoding.ue_encoding` relates the tag,
mask and shift expressions for those branches to the pure
`utf8_char` function for any code point up to U+10FFFF.
`UTF8Tag` also supplies the bitwise tag lemmas in the Latin-1
encoder. `UnicodeEqualExpression` evaluates the actual unsigned
arithmetic expressions, including the promoted integer constants.
The separate extracted helper `Py_UNICODE_IS_SURROGATE` tests
both endpoints of U+D800 through U+DFFF and short-circuits on a
smaller value.

`UnicodeEqualMatch` proves that a failing guard or byte comparison
justifies a result of zero. If a step succeeds, the remaining
problem is equality on the remaining code points and exactly the
unconsumed bytes. The string being tested may contain arbitrary
octets, including malformed UTF-8. It does not need decoding.

`UnicodeEqualPiece.wps_ue_piece` proves the generated comparison
blocks for each of those four widths. Their left-associated
short-circuit conditions check the available space first and
read subsequent bytes only while the prefix still agrees. The
two cursors stay in the same nonempty input allocation, allowing
an exact one-past end. No extra byte after the input is required.
The guard at width three also rules out surrogate code points.
A failed test returns zero immediately. A successful step
advances the cursor by precisely the selected width and returns
control to the loop. `UnicodeByteLoan` supplies the same
fractional byte access to this proof and to the ASCII comparator.

## Complete routine and client proofs

`UnicodeEqualLoop.wps_ue_loop` keeps separate indices for the
Python code points and the input bytes. Each iteration calls the
translated `PyUnicode_READ` on the physical payload, selects a
width at the three thresholds and invokes the corresponding
comparison blocks. A successful iteration increases the Python
index by one. The input index may increase by as many as four.
Reaching the end of the Python string returns the actual equality
test on the two input pointers. This rejects any unconsumed suffix.
The proof uses induction on the remaining code points and checks
the signed increment against the Python length on every back edge.

`UnicodeEqual.wp_PyUnicode_EqualToUTF8AndSize` and
`wp_PyUnicode_EqualToUTF8` discharge the scalar loop from the
source row, its alignment, the read and surrogate function
entries and the same getter entries as the direct paths. They
use `mem_compare` and `strlen_bytes` for the two C library calls.
`UnicodeEqualLinked.wp_client_equal_size` and
`wp_client_equal_utf8` supply those services with the verified
Caesium memory models and link the generated C clients to all
branches. As with the direct paths, callers supply a valid
source row and cache state. No canonical-width invariant is
needed. The comparison can observe a cached value different
from the current encoding whenever the supplied model permits it.

The [native probes](../examples/text/check_text.py) check both
entry points on width boundaries, truncated prefixes, altered
bytes and trailing garbage. They repeat the tests after filling
the UTF-8 cache, distinguish an embedded zero from a terminator
and reject surrogate encodings even when the byte pattern matches.

## Link to the API contracts

`UnicodeEqualApi.ue_inputs` borrows the row and its cache from
the receiver and runtime in one state. The physical storage class
matches the model's storage mode. The accessors, bytes and current
cache state all come back before restoring the caller's resources.

`UnicodeEqualStored.wp_client_equal_size_stored` establishes the
[storage-sensitive](../theories/Runtime/StoredText.v) contract
for the sized client under this loan. For a canonical storage
mode, `wp_client_equal_size_canonical` supplies the existing
`sized_spec` directly. The terminated variants use the same Iris
contracts with `ue_cstring` as the buffer predicate. It retains
the usual C string and requires its length to fit the signed
cast. The pointer and terminator alone give a bound on the
unsigned length.

## Write a character, then compare

The [write_equal client](../examples/write_equal/write_equal.c)
calls `PyUnicode_WriteChar` and, on success, immediately calls
`PyUnicode_EqualToUTF8AndSize` on the same receiver. Its
[API proof](../examples/write_equal/Api.v) allows one missing
unit if this write fills it. An initialized row always satisfies
the completion condition for an in-range replacement. The
successful result uses the storage and cache **after** the write.
A failed write returns `-1` with the original row and the exception
from the writer. It never calls the comparison.

The implementation proofs cover private compact objects with
a clear ASCII flag, including Latin-1, two-byte and four-byte
storage. A write may lower the largest code point without
changing the representation. `UnicodeCellsRaw` joins each
initialized cell into a contiguous range while retaining the exact
bytes and their provenance. `UnicodeMutableSource` lends that
range to the scanner, proves the indexed reads and restores
the writable cells. Only the direct ASCII branch of the original
entry proof needs canonical source bytes. The original
`wp_ue_entry` is still available with its stronger input premise.

`UnicodeWriteEqual.wp_write_equal_filled` links the generated
client to both extracted bodies, including the successful writes
and all comparison paths for these layouts. It preserves the input
buffer, cache and exclusive access to the updated row.
`wp_write_equal_row` gives the initialized case.
`UnicodeWriteEqualDiagnostic.wp_write_equal_diagnostic` proves
the early return on an invalid index or too-wide value, including
the priority of the index check. It uses the existing literal and
error services for the selected diagnostic. It requires no readable
input buffer and no entry for the comparison function.

`UnicodeAllocateWriteEqual.wp_allocate_write_equal` starts with
the extracted `PyUnicode_New(2, ch)` for any non-ASCII scalar
`ch`. Its allocation success continuation writes `b` at index 1
and runs the client twice. Completing the pair with `ch` and
comparing against its UTF-8 encoding yields 1. Replacing `ch`
with `a` and comparing against `ab` yields 0. The cold non-ASCII
layout rejects the second comparison on length alone, even
though both code points match. The proof retains the allocation
ticket and assumes the existing allocator callback, disabled
tracer and out-of-memory service. It does not assume zero-filled
payload bytes or prove final disposal.

The [native checks](../examples/write_equal/check_write_equal.py)
repeat the two calls in each storage width. They also cover a
nonzero write index, an embedded zero, trailing garbage and
failed writes with a null comparison pointer. Only the CPython
test harness allocates using `PyUnicode_New`. The translated
client uses the two Limited API entries.
