# CPython Unicode ordering

`UnicodeCompareClients.wp_client_compare` links the generated
Limited API call through `PyUnicode_Compare` to the client contract
`text_binary_spec CompareText`. The result includes the clear
exception indicator even when the strings compare as −1.
`UnicodeCompareBody.wp_unicode_compare` verifies the static
`unicode_compare` worker from CPython's `Objects/unicodeobject.c`
for all nine combinations of one-, two- and four-byte strings.
The theorem returns exactly the signed C encoding of
`Runtime.Text.compare_text` and restores the caller's resources.

## Extraction

The `unicodecompare` mode of `scripts/generate-cpython-runtime`
includes the public `PyUnicode_Compare` and the worker. It checks
declarations against both the pinned and projected translation
units. The two kind reads use the same checked state-byte projection
as [tail matching](cpython-unicode-tailmatch.md). The type-error
path has a fixed call shape for `PyErr_Format` with two type names.

RefinedC needs sequential statements for the comma-separated
cursor updates in the seven expansions of `COMPARE`. The generator
matches each complete loop including its return and absence of
`continue`, moves the two increments in order to the end of the
body, and gives the block-local variables distinct names.
It also renames the second local comparator result. The generator
rejects changes to the expected source shapes or changes to the
native code on the pinned target. These checks support the
projection. The Rocq proofs start from the generated Caesium.

## Comparison

`UnicodeOrder` isolates the common prefix length and proves that
comparing those prefixes, then the lengths on a tie, implements
lexicographic ordering. `NamedLocals` lets the worker split its
stack by name and regain all cells on return. The proofs follow the
nested switches through each arm, including the dedicated two-byte
loop. In the seven scalar cases the invariant records two cursors,
their remaining elements and the equal prefix. The first unequal
units are widened to unsigned four-byte values before comparison.
The exit test precedes each pair of reads.

`UnicodeCompareLoan` lends two aligned fractions of native units,
keeps any unused suffixes and returns the original resources.
The scalar loop needs a live left allocation for the cursor test,
including a zero-length comparison. It may form its end pointer
one past the compared range and never reads through that pointer.
Both strings must contain valid Python code points that fit their
respective widths. The worker also takes reversible access to kind,
data and length, independently for each object.

The byte pair uses the `mem_compare` contract. The four-byte pair
uses `wide_compare` over signed 32-bit `wchar_t` units on the pinned
ABI. Python code points are nonnegative and fit the signed type.
Both service contracts specify only the sign of their return
value. The proof follows both branches that normalize the result
to −1 or 1 and compares lengths when the service returns zero.
The other seven cases need neither library service.

## Public wrapper and client

`UnicodeComparePublic.wp_PyUnicode_Compare` follows both Unicode
subclass-flag checks, skipping the second when the first fails.
The error branch reads the actual exception cell, reloads both type
pointers and their names, and calls the fixed-shape formatter.
The formatter still has to provide the literal data, formatting
semantics and exception effect. This result covers control flow
through a failing type check. The public client contract takes two
known strings and therefore uses the successful type checks.

The equality shortcut compares the numerical addresses of live
objects. `wp_client_compare_self` needs just one type loan for two
arguments, no data fields and no worker. More generally coincident
addresses must represent equal texts. For different addresses,
`wp_client_compare_storage` takes two physical rows and links the
extracted accessors for length, kind and compact or indirect data.
The type and storage resources may be shared through reversible
loans. On scalar paths a retained fraction witnesses liveness for
a nonempty left operand. For an empty left operand the compact data
belongs to the live object allocation. Only empty indirect left data
in a scalar path requires a separate lifetime witness.

`UnicodeCompareApi.uo_inputs` states the remaining representation
obligation for arbitrary clients. It lends the two objects and their
storage from the pre-state and can restore the receiver and runtime
resources after the calls. `examples/text/check_text.py` exercises
all width pairs in the pinned runtime, different addresses with
equal text, the identity shortcut, embedded zero, surrogates,
ordering at the little-endian BMP byte boundary, subclasses with
overridden rich comparisons and invalid arguments on both sides.

## Linked memory models

`wp_client_compare_modeled` discharges both service contracts using
explicit Caesium models. `MemCompareAccess`, `MemCompareScan` and
`MemCompareUnits` verify a single loop over an element type and two
read-only array fractions. A per-element premise relates the stored
bytes to an integer that fits the promoted C `int`. Alignment and
stride follow the element type. The typed reads stop after the
first unequal pair, and a length of zero touches neither array.
`wp_memcmp` instantiates unsigned bytes. `wp_wmemcmp` instantiates
signed 32-bit units with the code-point bounds supplied by the
string representation. These are models of the two library
operations, independent of the host C library's machine code.

`wp_client_compare_rows` gives a one-call specialization for two
physical rows sharing one type record. It restores both object
types, the shared flags field and both source rows. The only extra
storage is a terminator fraction on the empty indirect scalar path.
That fraction witnesses liveness and the comparison leaves it
untouched.
