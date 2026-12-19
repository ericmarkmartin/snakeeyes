# CPython comparison with an ASCII C string

`UnicodeASCIIClients.wp_client_compare_ascii_storage` proves the
generated Limited API client against the extracted
`PyUnicode_CompareWithASCIIString`. It takes one readable Unicode
row and a NUL-terminated ASCII string. The result is exactly −1,
0 or 1 and both resources are returned. This theorem follows the
physical storage width, including strings whose contents would fit
a narrower representation.

## An observable width distinction

The byte path compares embedded zeros as ordinary bytes. The wide
path stops on a zero code point. If this happens before the end of
the Python string, CPython reports that string as longer.

For example, compare a two-character Python string containing
U+0000 then U+0001 with the C string `"a"`. On the pinned runtime
the ordinary one-byte row compares as −1. A C caller can construct
a private string containing λ then U+0001 and replace λ with U+0000
using `PyUnicode_WriteChar`. That row retains two-byte storage and
compares as 1. The test in `examples/text/check_text.py` also
exercises this case with a four-byte initial character.

`UnicodeASCIIOrder.uca_result_agrees` gives a sufficient condition
for the existing contents-based `Runtime.Text.compare_ascii`.
For an input with an embedded zero, either the row must be one-byte
or some character must exceed 255. All widths work for strings with
no embedded zero. `wp_client_compare_ascii` derives the existing
`bytes_spec CompareASCII` under this explicit representation
condition. The lower-level statement covers the example above.

## Extraction

The `unicodeascii` mode of `scripts/generate-cpython-runtime`
selects the pinned function from `Objects/unicodeobject.c`. It
checks declarations and uses the existing checked projection for
the one Unicode kind field. The frontend needs distinct names for
two block-local `data` variables and disallows a nested assignment
in the loop test. The generator renames the first local and moves
the assignment to the top of the loop, breaking when the original
short-circuit test is false. It checks the exact source uses and
the compiled native code at each step. The emitted Caesium has
unsigned octet loads for C characters. The pinned target's plain
`char` is signed. The ASCII premise keeps all those bytes and the
terminator in the common range.

## Proof structure

`UnicodeASCIIByte` reads the header length, gets the C length
through `strlen_bytes`, computes the unsigned minimum and lends
the two prefixes to `mem_compare`. Only their relative order is
needed. CPython normalizes nonzero results, then breaks a tie
using the full lengths. `IntegerMinimum` also supplies the signed
version used by substring and Unicode-to-Unicode comparison.

`UnicodeASCIIWide` uses the extracted `PyUnicode_READ` instead.
`UnicodeLocalRead` shares its local-call proof with the tail-match
worker. A wide receiver lends its trailing zero unit together with
the payload. The loop may read that unit before testing the C byte.
The two suffixes advance only on equal nonzero elements. The signed
index is then strictly below the header length. The proof includes
the repeated C byte loads, the short-circuited tests, the length
check on exit and the final C terminator check. Both header paths
can use compact or indirect data. The byte path takes library
contracts for `strlen` and `memcmp`. The scalar path uses neither.

## Linkable memory models

`UnicodeASCIIModel.wp_client_compare_ascii_row` links both memory
operations to explicit Caesium models. `CStringModel.wp_strlen`
scans one unsigned character at a time through the first zero and
restores all bytes. The allocation bounds imply the index and every
increment fit `size_t`. This model also supplies the general
`strlen_bytes` contract for other callers. The comparator uses
the shared [sign-only model](cpython-unicode-compare.md).
`wp_client_compare_ascii_modeled` connects the same two function
bodies to the contents-based client theorem. Neither linkage needs
a proof about the host platform's optimized library code.

## A storage-aware API

`Runtime.StoredText` augments the text queries with a function
from the current runtime state and object identity to one of
three storage classes. ASCII and Latin-1 use the same byte
comparison, while UTF-8 equality has a separate ASCII fast path.
Two- and four-byte storage share the wide policy.
`UnicodeASCIIStored.wp_client_compare_ascii_stored` links the
generated ASCII comparison client, all modeled library calls and
the extracted body to this profile. Its row loan records which
class is present, allowing even a wide row containing only zeros.

For runtimes that represent strings by their narrowest class,
`stored_query_canonical` proves that the resulting answers agree
with `Runtime.Text`. The proof uses the cache consistency field in
`text_model` and shows the strict increase in UTF-8 byte count for
strings with at least one non-ASCII character. The corresponding
Iris and Caesium `stored_bytes_canonical` and
`stored_sized_canonical` equivalences preserve the previous
contracts in both directions. `examples/text/Stored.v` forwards
the three generated clients through the new specifications.

A second native fixture constructs a private Latin-1, BMP or wider
string and overwrites its first character so that it contains
`"ab"`. On the pinned release build, both `PyUnicode_EqualToUTF8`
and `PyUnicode_EqualToUTF8AndSize` then return 0 for `"ab"` while
the UTF-8 cache is cold. Populating it with
`PyUnicode_AsUTF8AndSize` changes both answers to 1. The pure
`stored_utf8` query models the cold length guard and the cached
byte comparison. These tests characterize the observed release
build and make no guarantee about debug builds or other versions.
