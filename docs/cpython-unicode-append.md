# Unicode conversion and concatenation

The `unicodeappend` generator extracts `PyUnicode_Concat`,
`ensure_unicode`, `PyUnicode_FromObject`, `_PyUnicode_Copy`,
`PyUnicode_Append` and `Py_TYPE` from the preprocessed
`Objects/unicodeobject.c` in CPython 3.13.15. The generated module
retains those source bodies for review. Extraction checks the called
signatures against the original unit and the reduced declarations,
the offsets of the used object and type fields, the operands of each
format call, the source sites of the internal errors and the exact
diagnostic literals.

Three calls to `PyErr_Format` use a checked fixed-arity adapter.
The proof supplies the actual exception pointer, format address and
type name. An application reaching a diagnostic must supply the
formatter and its effects, including any reentry and pending exception.
The adapter check compares optimized native object code. It does not
give a semantics for arbitrary variadic calls.

The projection gives the two `Py_CLEAR` temporaries explicit types.
It also replaces three `PyUnicode_KIND` bitfield expressions with
calls to the state-byte helper checked by the `unicodechar` mode.
The generator checks ordinary optimized code with those calls expanded
as macros. It also checks inlined helper calls with GCC's temporary
expression replacement disabled, since this pass can exchange the
two independent loads in the append width comparison. These native
checks concern the pinned x86-64 target. The proofs reason about the
generated Caesium evaluation order and require read-only observations
of the relevant fields.

## Which argument is checked first

`UnicodeEnsure.wp_ensure_unicode` checks the Unicode feature bit on
the left operand. `UnicodeConcatArguments.wp_uc_arguments` proves
that this failure exits before any right-hand access. The right
operand uses its own feature check and diagnostic. Each failure
reloads the type name and passes the corresponding literal to the
adapter. Both feature checks can borrow the same type flags.

`UnicodeFromObject.wp_PyUnicode_FromObject` first compares with
`PyUnicode_Type`. Exact strings take the new-reference path. The
remaining objects undergo a feature test, leading to a storage copy
for a subtype or a third diagnostic for a non-string. This theorem
takes the selected copy, retain or formatting operation as a premise.

## Exact strings and the empty singleton

`UnicodeFromExact.wp_client_from_exact` verifies the generated
`client_from_object` using the extracted exact test, `_Py_NewRef`
and `Py_INCREF`. The count obligation is `can_retain`, which supplies
a positive physical low word and closes the logical ownership update
after the actual increment or saturation.

`UnicodeConcatEmpty.wp_client_concat_empty` verifies the generated
`client_concat` for two exact strings when at least one is the runtime
empty singleton. Both type tests run before the comparisons.
The extracted `unicode_get_empty` obtains the singleton from the
runtime object. A left match selects the right operand, including
when both are empty. Otherwise a right match selects the left operand.
Calling `PyUnicode_FromObject` on the selected string returns its
address with one new reference. The proof uses readable type fields,
the runtime bound and count access. It needs no allocator, copy or
diagnostic contract. An empty string subtype need not be that
singleton, so the selection proof uses address comparison.

The native `examples/text` tests exercise identity and reference counts
on exact inputs, plain-string results for subtypes, embedded NULs,
surrogates, all character widths and the three distinct type messages.

## Lengths and allocation

`UnicodeJoinProbe` supplies reusable read permissions for length,
storage class, unit width and the payload pointer. Each observation
restores the borrowed permission, allowing two successive observations
of a single record. `SizeSum` proves the signed addition and the test
against `PY_SSIZE_T_MAX - right_len` for two arbitrary length reads.
Byte and bytearray concatenation use the same arithmetic lemmas.

`UnicodeJoinAllocate.uj_allocate_reserved` links a positive character
count and the maximum of a storage class to the extracted
`PyUnicode_New` and its memory-error reserve. The sum may fit in
`Py_ssize_t` while the header, payload and terminator exceed the
allocation limit. This case takes the error path before calling
the allocator. A successful call returns the stronger byte-size
bound along with the initialized header, uninitialized payload,
terminator, allocation ticket, type count and restored reserve.

## Copying storage

`UnicodeClone.wp__PyUnicode_Copy` checks the Unicode feature again.
The negative branch passes the pinned source filename and line 2419
to the internal-error helper. On the positive branch the extracted
body measures length and maximum character value, allocates storage,
and tests the result before accessing either payload pointer.
An allocation failure returns NULL without entering the copy.

`UnicodeCloneMove.wp_clone_move` reads the destination pointer, the
source pointer and the source kind in order. `UnicodeCloneSpan`
proves that the signed product of character count and unit width
fits before its cast to `size_t`. The byte-copy proof uses
`MemCopyModel.memcpy_body`. It allows a fractional read permission
on the source and needs a writable destination. A zero-length
span still carries a valid address. The model verifies a byte loop
with the required behavior and leaves linkage to the host C library
as a separate obligation. `PayloadCall` shares the pointer getter
rule with the bytearray view.

## Plain copies of string subtypes

`UnicodeCloneClients.wp_client_subtype_reserved` verifies the generated
`client_from_object` for a nonempty Unicode subtype. The object may
have compact or indirect data. The source type address must differ
from `PyUnicode_Type` and have the Unicode feature bit. The proof
uses live type fields for the address test, then lends the same
source flags to both feature checks. The input stays readable across
the entire operation, including allocator effects.

`UnicodeJoinSource.uj_source` relates the character count, width,
ASCII flag, payload address and exact raw bytes. It allows fractional
access to the input bytes. Its width-dependent length equation covers
embedded NUL units. It imposes no decoding invariant by itself.
On success the output has identical bytes, a separate zero unit,
a fresh low count of one, an initialized plain-string header and
the original allocator ticket. `UnicodeState.state_access` lends
the actual state byte and returns the same permission fraction.
This lets `PyUnicode_DATA` inspect the new record while preserving
full ownership of the header. The existing read-only contracts
specialize these stronger getter proofs.

The allocator chain starts with `new_services` and the shared reserve
profile. It verifies both allocation and the reserved MemoryError
path under their existing allocator, tracer and recovery assumptions.
The physical source and type fields are returned on both paths.
No Python-level attribute, conversion or representation callback
is needed for this conversion.

`UnicodeCloneEmpty.wp_client_subtype_empty` handles the zero-count
case. `PyUnicode_New` returns the immortal empty singleton. The source
can have a different storage width. The generated code still reads
both payload pointers and the source kind before the zero-length
copy. This proof needs the singleton's state and bounds, with no
allocator or reserve premise.

## Concatenation after the singleton tests

`UnicodeConcat.wp_PyUnicode_Concat` follows the extracted dispatcher
through both operand checks, singleton comparisons, signed length
guard, allocation, the pair of fast copy calls and the return.
`UnicodeConcatPlain.wp_client_concat_regular` specializes the generated
C client to two Unicode objects of the same known type, each distinct
from the empty singleton. It preserves both type fields, the singleton
type field and the shared type flags. The operands may alias if their
read permissions can be split.

`UnicodeJoinMeasure` saves the two lengths before testing for
overflow. The diagnostic passes the actual overflow-error symbol
and the literal `strings are too large to concat` to `PyErr_SetString`.
That call remains a premise on this path. `UnicodeJoinMaximum`
proves the maximum of the two storage classes using the emitted
unsigned comparison. `UnicodeJoinCreate` calls the allocator,
testing the new pointer before accessing it. `UnicodeJoinCopy`
places the first source at destination position zero and the
second at the first source's character count. These offsets are
in code units. The general proof takes the concrete allocation
and two fast-copy operations as continuations. The same measurement
and copy lemmas can be used by `PyUnicode_Append`.

## Exact equal-width transfers

The `unicodecopy` generator adds the private
`_PyUnicode_FastCopyCharacters` and `_copy_characters` bodies.
Their original preprocessed code is kept in `UnicodeCopyCode`.
The six expansions of `_PyUnicode_CONVERT_BYTES` have block-local
names that collide in the frontend's flat local namespace. Each
expansion gets distinct local names. The scalar assignment advances
its two independent cursors in separate statements. The discarded
integer return in the wrapper loses its cast to void. The projection
checks the source patterns, occurrence counts, called signatures
and optimized native code on x86-64. A second native check covers
factoring the two kind-bit reads into the same helper used for
Unicode character access.

`UnicodeFastCopy.wp_fast_empty` runs both bodies for a zero count.
It needs neither header nor payload. For positive counts,
`UnicodeCopySame.wp_fast_same` checks the two widths and data
pointers and follows the unchecked branch selected by the fast
wrapper. `UnicodeCopyAt` derives the signed offset and length bounds
in bytes from the allocation limit. `UnicodeCopyPair` splits the
destination at the left payload's byte length, executes both copies
and rejoins it. It keeps the source fractions, the full new header,
the canonical zero at the end and the allocation receipt.
The model of `memcpy` requires separate source and destination
ranges. The proof does not rely on a scan for the first zero byte.

`UnicodeConcatReserve.wp_client_concat_reserved` links the C client
through these calls and the checked `PyUnicode_New` allocation and
reserve paths. On failure it returns NULL, the recovered exception
state and unchanged type count. On success the object owns the
concatenated byte sequences and its type has gained a reference.
This specialization assumes the combined length is positive and
representable as a signed size, both inputs differ from the empty
singleton, and their code unit widths agree. In particular ASCII
and Latin-1 can mix. `UnicodeJoinText.uj_concat_text` converts the
physical result to a record for the concatenated code points given
the two input representations. It admits embedded zeroes, lone
surrogates and over-wide storage.

The general continuation theorem remains available for other widths
and error paths. The checked public copy operation, the allocator's
external services and the semantics of arbitrary C library routines
remain outside this result.

## Shared native-width loops

`NativeRoom` expresses writable capacity in code units. The
widening lemmas in `UCS4Group`, `UCS4Step`, `UCS4Branch` and
`UCS4Loop` accept separate source and destination widths. Each
unrolled iteration writes four elements before advancing its
cursors. A scalar iteration has one unindexed store. The comparison
proof separates pointer bounds from the resource showing the
allocation is live. UCS4 export uses the trailing zero unit.
`FromWideRoom` re-exports the common destination predicate.

## Widening both operands to a common width

`UnicodeConcatText.wp_client_concat_text` removes the equal-width
condition. It takes valid input representations and aligned data
pointers. The generated client now returns either the recovered
failure state or a plain string holding the native encoding of
the two code-point sequences in order. The caller keeps the input
resources in both cases. The same type, singleton and total-length
constraints as above apply.

The proof uses the equal-width byte copy for either matching
operand. `UnicodeCopyCases` checks each widening arm against the
generated block labels and local variables. `UnicodeCopyDispatch`
evaluates the short-circuit comparisons for one to two, one to four
and two to four bytes. `UnicodeCopyStart` repeats the data getter
calls made by the macro, computes the element distance from the
source pointers and rounds down to a multiple of four by the
actual unsigned mask. For a zero count the worker returns before
this loop. Otherwise a fraction of the nonempty input witnesses
allocation liveness. The loop can reach
a one-past cursor without reading it. The final proof rejoins that
fraction and splits the output in units of the selected result
width, even when the left string occupies fewer bytes.

The narrowing arms are unreachable under the maximum calculation.
The conclusions concern the unchecked fast-copy wrapper in this
caller. The full checked copy and arbitrary overlapping ranges
are outside the proved case.

## Appending with a missing operand

`UnicodeAppendArguments` proves the first branches of
`PyUnicode_Append`. The address of the left slot is checked before
the load. Given a slot, the guard checks for a NULL right operand,
then a NULL left value, then the left and right type flags. The
short-circuit proof requires only the type checks reached.

`UnicodeAppendDiagnostic` links `PyErr_Occurred`, the current-thread
getter and the exception header read. With a pending error the
old state is passed on to cleanup. An empty indicator reaches
`_PyErr_BadInternalCall`. The call sites in this version are
`Objects/unicodeobject.c` lines 11249 and 11256. The formatting
adapter, its exception transition and the thread and symbol loans
are explicit inputs. The diagnostic services are unnecessary when
the indicator is occupied.

`UnicodeAppendNull.wp_client_append_missing` and
`wp_client_append_del_missing` prove the corresponding
`Runtime.StringMutation.append` cases for a writable strong slot
with a missing left or right operand. The proof runs the generated
clients and the CPython append, cleanup and release bodies. It
requires a testable right pointer, physical release counts and
the deallocator obligations from the release model. Both cases
leave the slot NULL. The consuming wrapper also runs
`Py_XDECREF` on the right operand. A NULL slot address has its
own theorem, `wp_client_append_no_slot`, since no writable slot
exists in that case.

`ClearSlot` now handles the shared `Py_CLEAR` expansion in both
the Unicode and bytes implementations. Its continuation can use
the cleared slot during release. The two strong-slot theorems
above frame that slot during release. The native tests additionally
observe NULL from a Python finalizer, including with a pending error.
These diagnostics exercise behavior of the pinned CPython bodies.
They do not extend the documented argument domain of the C API.

## Appending the empty singleton

`UnicodeAppendEmpty` links the generated `client_append` to the
extracted `PyUnicode_Append` body on both singleton shortcuts. With
two non-NULL operands the implementation checks both type flags
before comparing object addresses to the empty string in the
runtime state. The proof takes a bound for that runtime object
and reversible field loans for the two checks. Equality with the
singleton is about address bits. A subtype instance with zero
characters can follow a different branch.

* `wp_client_append_empty_left` proves the old left reference
  is released, the right one is retained and the slot stores
  that same right object, including a subtype. The release
  continuation returns the resources for the retain. The two
  count accesses can therefore use the same storage.
* `wp_client_append_take` instantiates the generated decrement,
  unsigned sign-bit guard, inline new reference and low-word
  increment on a saturated singleton and a positive right count.
  This requires the upper half of the old count for the full-width
  read and the low half for the increment. The new low count
  saturates at the unsigned maximum.
* `wp_client_append_self_empty` uses a single set of fields and
  count storage for both arguments. The first shortcut wins and
  the original singleton and saturated count are returned.
* `wp_client_append_empty_right` proves a distinct left value
  stays in the slot, with no accesses to either reference count.

The native string mutation tests exercise these cases through all
three append wrappers. They also check that, on the ordinary
copying success path, a subtype finalizer can still observe the
old address bits in the slot. It never dereferences that pointer.

## Ordinary append in the C implementation

`UnicodeAppend.wp_PyUnicode_Append` verifies the exported C control
flow against `ua_request`. The contract separates the services
needed by each path. When both singleton comparisons miss, a length
overflow reports before testing modifiability. A failed resize or
allocation goes through the common cleanup. On a successful resize
the body reloads the destination through the slot and copies the
right input at the old left character count. The destination can
move. On fresh allocation both copies complete before releasing
the old left reference and storing the result.

`UnicodeAppendProbe.ua_probe_guard` implements the decision using
a read of the full count, then checks for the absence of a cached
hash, interning and a subtype on the left. It checks the exact
right type, compares the two storage widths and tests for a
change out of ASCII. The last test matters even for equal widths.
Latin-1 and ASCII both use one byte per character but the compact
headers have different sizes. The proofs use the checked state-byte
accessors for the bitfields. The guard short-circuits, so a count
other than one needs only the uniqueness probe. The earlier
`read_unicode_modifiable` proof and this special case share the
first branch in `wp_modify_unique`.

The general theorem takes a resize service with a status result
and a slot postcondition, plus allocation, copy, report and release
obligations on the paths which call them. The release continuations
in `UnicodeAppendFinish` distinguish a cleared slot during error
cleanup from an unchanged slot before a successful replacement.
These continuations can include a reentrant finalizer.

`UnicodeAppendText.wp_client_append_text` discharges the ordinary
shared-left path for the generated client. The precondition
`ua_text_ready` requires two inputs with the result type, both
distinct in address from the empty singleton, a positive combined
character count fitting `Py_ssize_t`, and a left count above one.
The proof uses the concrete uniqueness probe, maximum calculation,
`PyUnicode_New`, fast copy and decrement bodies. It needs no resize,
hash, interning or finalizer service. The allocator and memory-error
reserve requirements match those of the concatenation proof above.

On success the caller's slot owns a fresh encoded concatenation,
including when the two source widths differ. On allocation failure
it holds NULL and the memory-error reserve has supplied the error.
Both outcomes return the sources, update the left count and track
the type count. `SharedCount.shared_step` decrements a mortal count
and preserves counts whose low 32-bit word has its sign bit set.
As for the empty
shortcut, the decrement requires both halves of the eight-byte count.

## Consuming the right reference

`UnicodeAppendWrappers` links two more generated clients to the
same shared-left proof. `wp_client_append_del_text` follows
`PyUnicode_AppendAndDel` through the call to `Py_XDECREF`.
With a separate right count above one it accounts for one release
on either outcome. `wp_client_append_copy_text` first runs
`Py_NewRef` and the inline retain. For a positive mortal count whose
increment stays below the sign transition the final decrement
restores the original count. `shared_after_retain` covers the
remaining counts, including the transition to immortality.

`wp_client_append_copy_alias` uses one physical count for a shared
left and right object. The source fields and payload must allow two
read shares. The initial retain changes the count seen by
`unicode_modifiable`. The append releases one reference and the
consuming wrapper releases another. The theorem lets the caller
supply the last-owner continuation from the intervening state,
including the final slot and any pending error. For an initial count
above one, `wp_client_append_copy_shared` discharges both releases
with no destructor premise.

`examples/string_mutation/AppendCopy.v` supplies the common argument
and forwarding proof for the API-level and concrete uses of this
client. The native tests use all sixteen pairs of ASCII, Latin-1,
two-byte and four-byte inputs, including an embedded zero and
self-aliases, through all three generated wrappers.

## Extending a private compact string

`UnicodeDropClients` links the three generated wrappers to the
mutable-left path through `wp_client_append_private`,
`wp_client_append_del_private` and `wp_client_append_copy_private`.
The left operand owns its compact allocation at count one, with
no hash, interned reference or separate UTF-8 cache. The right
operand is a distinct exact string, with a readable, aligned source
and positive length. Neither operand denotes the empty singleton.
The total fits the signed byte limit of the left storage class.

`UnicodeMoveGate.um_decide` proves that the width and ASCII guards
accept exactly the pairs where `join_class` leaves the left class
unchanged. This distinguishes ASCII from Latin-1 even though both
use one-byte units. The proofs use the same full permissions to
establish the ordinary type checks, length, modifiability and
width decision and to transfer the block to the allocator.

On success the [compact resize](cpython-unicode-resize.md)
returns a prefix at the address now in the slot.
`UnicodeMoveSuffix` proves that the extracted fast copy fills
exactly the rest of the payload at the character offset. The slot
then owns the concatenation and its terminator. The proof allows
a moving allocator and a narrower right representation.

A failed resize leaves the left object intact, and the memory-error
reserve supplies the pending exception. `UnicodeMoveRelease`
follows the subsequent `Py_CLEAR` through the NULL store, last
`Py_DECREF` and `_Py_Dealloc`. The type's destructor therefore
runs with a zero count after the slot was cleared. Both outcomes
preserve the right source and type fields. The two consuming
wrappers also account for the right reference as above, using a
separate live right count.

## Releasing the compact object

The `unicodedrop` mode extracts the full `unicode_dealloc` switch
and the type reader. The proof takes the non-static, non-interned
case. It establishes this case from the stored state byte before
examining the cache. No dictionary or immortalization service is
needed there. The cache check and compactness check skip the two
separate-buffer frees. In particular the short-circuit conjunction
skips the indirect data-pointer load at offset 56. A short compact
ASCII allocation need not even reach that offset.

`ObjectFreeSlot.wps_type_free` proves the common final
`Py_TYPE(obj)->tp_free(obj)` call used by the ordinary object,
bytearray and Unicode destructors. `UnicodeMovePack.um_pack_cells`
reassembles the zero-count header, padding, payload and terminator
as a single aligned object allocation. `UnicodeDropBinding` uses
the extracted `PyObject_Free` dispatch and the same fixed allocator
installation as the preceding `PyObject_Realloc`. The table's
callbacks and the reserve setup remain external premises. The
reference tracer is disabled in this specialization.

The layout projection uses the low two bits and the top bit of
the state byte for interning and static allocation. It preserves
the masked interning write in the unproved interned branch. The
generator checks both reads and the write for every possible
byte against the native bitfields. It also makes the implicit
non-NULL test on the indirect pointer explicit for RefinedC. It
compares object code for that adjustment and the projected store
at `-O2`. For the full comparison it disables temporary expression
replacement on both sides, since GCC otherwise merges the two
byte reads only in the projected version. These compiler and
layout checks supplement the proofs of the translated bodies.

The native tests repeat all sixteen width pairs with a sole-owner
left. A successful direct character write first checks that the
mutation guard can pass. Rejected arguments exercise last-owner
cleanup. The resize-failure proof does not require exhausting
native process memory.
