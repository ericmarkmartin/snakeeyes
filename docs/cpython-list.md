# CPython list mutation and indexed reads

[wp_PyList_Append_reserved](../implementations/cpython/ListServices.v)
follows an append from the public function through the list stores, growth
calculation, memory wrapper and error recovery. The input is a valid list
with a concrete array of object pointers. The appended value may be the
list itself.

| Path | C result | Array and header | Exception indicator |
| --- | --- | --- | --- |
| Spare capacity | 0 | Same base and capacity, new item at the old length | Clear |
| Successful growth | 0 | Possibly moved array, preserved prefix, new item and larger capacity | Clear |
| Failed allocation or oversized request | −1 | Original array, size and capacity | Selected reserve `MemoryError` |

The [spare-capacity theorem](../implementations/cpython/ListAppend.v)
only needs write access to the next slot and the relevant fields. It
requires no allocator or exception service. [ListAllocated.v](../implementations/cpython/ListAllocated.v)
handles arbitrary capacities given the memory API and a continuation for
`PyErr_NoMemory`. [ListServices.v](../implementations/cpython/ListServices.v)
discharges these calls using the extracted `PyMem_Realloc` and
`PyErr_NoMemory` bodies with the same `_PyRuntime`.

## From the physical heap to the API

[ListAppendApi.v](../implementations/cpython/ListAppendApi.v) proves
`CAPI.Mutation.append_spec`. [ListClients.v](../implementations/cpython/ListClients.v)
also gives the language-independent Iris contract specialized to the
Caesium binding and links the generated `client_list_append` to CPython.
The sequence model must allow a failed resize to preserve the sequence
world and set the particular exception selected by the reserve.

[ListRuntime.v](../implementations/cpython/ListRuntime.v) combines the
sequence store with [list rows](../implementations/cpython/ListRows.v),
physical count words and a separate exception reserve. Each published
list has a corresponding physical header and pointer array. A private
list must have an unfilled slot. Caller handles either carry a root
or identify a resident object guaranteed live across the call.
[The count transfer proof](../implementations/cpython/ListCounts.v)
accounts for each occurrence of an incoming edge, including self-edges
and repeated references. On success it converts the temporary retain to
one additional graph edge and leaves the client's root multiset unchanged.
The bound on an allocated byte range implies that even the largest
represented list admits the signed length increment.

## Growth and rollback

The receiver must have bit 25 of `tp_flags` set. A live reference count
provides the allocation evidence for the new item's non-null test.
`_Py_NewRef` runs before the spare-capacity check. On the fast path,
`PyList_SET_ITEM` writes the pointer, then `Py_SET_SIZE` publishes the
length. The slow path calls `_PyList_AppendTakeRefListResize`.

[ListResize.v](../implementations/cpython/ListResize.v) verifies
`list_resize` for any positive signed target length.
[The capacity check](../implementations/cpython/ListResizeCheck.v) skips
reallocation when the new length fits and is at least half of the old
capacity, rounded down. For a sparsely filled list the request can shrink
the array. [The prefix proof](../implementations/cpython/ListReallocApi.v)
shows that the common region still contains every initialized pointer
needed by the caller.

For requested length `x`, the initial proposal is
`4 * ((x + x / 8 + 6) / 4)` with integer division.
[ListGrowth.v](../implementations/cpython/ListGrowth.v) proves the
equivalence to the unsigned mask expression and at least three slots of
slack. The proposal stands for one-element growth or shrinking. If
the increase exceeds the proposed slack,
[ListGrowthRound.v](../implementations/cpython/ListGrowthRound.v) proves
the alternate calculation `4 * ((x + 3) / 4)`. The append proof assumes
the signed length increment fits in `Py_ssize_t`. If the selected
capacity exceeds `PY_SSIZE_T_MAX / sizeof(void *)`, the implementation
skips reallocation and reports failure.

[ListRollback.v](../implementations/cpython/ListRollback.v) proves that
failure releases the temporary reference without calling the deallocator.
The proof joins the low count word and the aligned zero upper half before
the eight-byte read. A mortal count returns to its previous value. An
increment that crosses the immortal threshold sticks, as does saturation.
The theorem `rollback_matches` restores the relation to the original
logical count in every case. The [reference-count translation](reference-counts.md)
documents the checked decrement expansion and the sign-bit specialization
needed above the signed narrowing range.

## Storage and clients

[ListSlots.v](../implementations/cpython/ListSlots.v) represents an array
by its Mem-domain allocation ticket, exact pointer bytes and arbitrary
tail bytes. A null base with zero capacity is allowed.
[ListReallocApi.v](../implementations/cpython/ListReallocApi.v) applies
the [memory contract](cpython-memory.md) to show that all initialized
pointer bytes, including provenance, survive growth. It extracts just the
slot to initialize and returns a continuation that rebuilds the complete
allocation after the write.

[ListSlotArray.v](../implementations/cpython/ListSlotArray.v) lends the
initialized prefix as a `pointer_array`. The in-range
[PyList_GetItem proof](../implementations/cpython/ListGet.v) returns
the selected pointer and restores all write permissions. The caller
retains responsibility for the lifetime of the borrowed object.
The [spare](../examples/length/PairedSpare.v) and
[full](../examples/length/PairedBlock.v) client proofs use self-append
inside a dynamically dispatched length slot. A full two-item list asks
for eight slots, or 64 bytes, before the slot can publish length three.

## Borrowed and owned reads

[wp_list_read](../implementations/cpython/ListReadApi.v) covers
`PyList_GetItem` and `PyList_GetItemRef` with the same runtime as list
mutation. [ListReadClients.v](../implementations/cpython/ListReadClients.v)
links both generated callers and gives the Iris binding. The borrowed
case returns a pointer valid in the current world. The owned case calls
the extracted `_Py_NewRef` and `Py_INCREF` and produces a root backed
by the updated count. Both calls preserve the allocation and its write
permissions. The caller can use the list for subsequent mutations.

[IndexLoans.v](../implementations/cpython/IndexLoans.v) separates each
inspection of the type, size or element from its physical representation.
The read-only array projection satisfies this interface. A mutable list
instead [lends](../implementations/cpython/ListReadLoans.v) a full
size cell or the occupied prefix of its writable allocation. Restoring
the exact permissions after each load lets the error path hand the
entire runtime to the setter.

The original `valid_index` body suffices on nonnegative indices.
[wp_list_read_nonnegative_hit](../implementations/cpython/ListReadApi.v)
derives that bound from a successful lookup and discharges both read
modes without an error setter or diagnostic globals.
The all-signed result uses the same unsigned specialization as replacement.
The [read error obligations](../implementations/cpython/IndexError.v)
cover access to the exception cell, the message inside `_PyRuntime`
and the effect of `PyErr_SetObject`.

## Insertion

[wp_PyList_Insert](../implementations/cpython/ListInsertApi.v) proves
`CAPI.Array.list_insert_spec` for any signed index, including both
`Py_ssize_t` limits. [The client proof](../implementations/cpython/ListInsertClients.v)
specializes the language-independent contract and links the generated
`client_list_insert` to the implementation.

The [public function](../implementations/cpython/ListInsert.v) checks the
list feature and delegates to [ins1](../implementations/cpython/ListIns.v).
This helper first calls `list_resize`. The retain happens only after
success, so allocation failure leaves the incoming count unchanged.
[Clipping](../implementations/cpython/ListClip.v) adds the old length to a
negative index once, then clamps it to the valid insertion interval.
[The descending loop](../implementations/cpython/ListShift.v) moves the
suffix one cell to the right and leaves a writable gap. Moving an old
pointer preserves the corresponding strong edge. The final store installs
the result of `_Py_NewRef`. [ListInsertCounts.v](../implementations/cpython/ListInsertCounts.v)
uses a permutation to show that insertion anywhere adds exactly the same
one incoming reference as append.

The `listinsert` extraction adapts the loop condition because RefinedC
rejects the value-producing decrement in `--i >= where`. The generator
matches the complete loop and changes it to
`for (i = n - 1; i >= where; --i)`. Both forms decrement the local index
once before each test, including the last one. The proof covers the final
value −1 when inserting at zero. The optimized object comparison includes
a probe of the static helper. The proof is over the adapted body.

## Reversal

[wp_PyList_Reverse](../implementations/cpython/ListReverseApi.v) proves
the reversal case of `CAPI.Mutation.order_spec` with the same representation
as append. A permutation leaves each incoming edge multiplicity unchanged.
[wp_linked_list_append_reverse](../implementations/cpython/ListReverseClients.v)
links the generated client to both CPython bodies. Appending `y` to
`items` and reversing gives `y :: rev items`. On a failed resize the
client skips reversal and propagates the exception.

[The public function](../implementations/cpython/ListReverse.v) checks
the list feature and length. Empty and one-element lists bypass the slice
helper, so a null base is safe for an empty list. The
[loop proof](../implementations/cpython/ListReverseLoop.v) starts with
a nonempty slice and its one-past pointer. Each iteration swaps two
pointer cells, then advances both endpoints inward. An already swapped
cell supplies the liveness evidence for the final comparison when even
length leaves no unprocessed cells. The proof preserves pointer provenance,
the allocation ticket and all spare bytes through
[list_slots_modify](../implementations/cpython/ListSlotUpdate.v).

The `listreverse` extraction uses one checked adaptation. RefinedC tries
to apply integer arithmetic conversions to the pointer in the discarded
expression `--hi;`. The generator matches the entire loop, verifies the
two occurrences and expands each to `hi = hi - 1;`. It compares optimized
object bytes before and after this change, including a probe that calls
the static helper directly. The proof targets the adapted translation.
The comparison checks this build and does not establish general compiler
correctness.

## Replacement and reference ownership

[wp_PyList_SetItem](../implementations/cpython/ListSetApi.v) proves
`CAPI.Array.list_set_spec` for a published list. The caller gives up one
owned reference to the new value on **both** outcomes. The proof tracks
the physical stores and the order of callbacks in the
[extracted function](../implementations/cpython/ListSet.v).

* On a hit, CPython writes the new pointer before dropping the previous
  item. [transfer_replace](../implementations/cpython/ListSetCounts.v)
  turns one root into an incoming edge and the previous edge into a
  temporary root. This preserves every count, including when the two
  objects coincide. The old item's finalizer can observe the update and
  may change the list again before the call returns 0.
* On a miss, CPython drops the incoming item before reading
  `PyExc_IndexError` and calling `PyErr_SetString`. The error arises in
  the world returned by that release. The call returns −1. The
  [remaining error obligations](../implementations/cpython/ListSetError.v)
  cover access to the exception cell and the exact assignment diagnostic
  plus the effect of the setter.

[ListSetRelease.v](../implementations/cpython/ListSetRelease.v) uses the
extracted `Py_XDECREF` and decrement path with the unsigned immortality
test. The count representation supplies both halves of the eight-byte
field. The release relation must allow an unchanged world. Only a last
mortal reference requires a deallocator call. Its contract receives the
zero count, all other count permissions and the current list rows, and
must restore the runtime after any reentrant work. A positive external
count for every object rules this case out.

The `listset` extraction checks helper types, field offsets and the two
literal substitutions against the pinned source. The original
`valid_index` helper suffices for nonnegative indices. The all-signed
proof uses the [unsigned byte view](../implementations/cpython/UnsignedIndex.v)
for that helper. [ListSetClients.v](../implementations/cpython/ListSetClients.v)
gives the Iris binding and links the generated `client_list_set` through
the extracted [retain path](../implementations/cpython/ListRetain.v) and
the stealing call. The caller keeps its original handle in either case.

## Deletion, rollback and clear

[wp_delete_one](../implementations/cpython/ListSliceApi.v) proves
`PyList_SetSlice(p, i, i + 1, NULL)` at any occupied position of a
published list. It gives the ordinary `splice_post` and preserves the
receiver handle. The implementation follows `PyList_SetSlice`,
`list_ass_slice` and `list_ass_slice_lock_held`. The NULL replacement
skips conversion of an iterable. [ListSlicePost.v](../implementations/cpython/ListSlicePost.v)
shows that clipping removes exactly the selected occurrence.

| Path | Result | Row and release |
| --- | --- | --- |
| Last remaining item | 0 | Publish an empty row, drop the item, then free the detached allocation |
| Positive new size, storage retained | 0 | Shift the suffix and shorten the row before the drop |
| Successful reallocation | 0 | Install the possibly moved allocation and shorter row before the drop |
| Failed reallocation or oversized request | −1 | Move the suffix back, restore the saved pointer and retain every original edge |

For a positive new size, [ListSliceDelete.v](../implementations/cpython/ListSliceDelete.v)
proves that the displaced pointer fits in the stack recycle buffer.
[ListMove.v](../implementations/cpython/ListMove.v) shifts the suffix
and [ListSliceRollback.v](../implementations/cpython/ListSliceRollback.v)
restores it on failure. The [memmove model](../implementations/cpython/MemMoveModel.v)
and [memcpy model](../implementations/cpython/MemCopyModel.v) are
Caesium implementations of the required byte operations. The proofs use
these models at the library calls. A system libc would need separate
verification. Both directions of overlap preserve the copied pointer
bytes and their provenance. Deleting the final position of a longer
list exercises a zero-byte move from a one-past pointer.

[ListDeleteCounts.v](../implementations/cpython/ListDeleteCounts.v)
transfers the displaced edge to a temporary root without changing any
physical count. A finalizer can see the committed row and may change
it again. The slice model must allow the release effect as cleanup of
the singleton segment, including the unchanged state when the count
stays positive. [ListSliceFastApi.v](../implementations/cpython/ListSliceFastApi.v)
rules out resizing failure for known capacities satisfying the in-place
guard. A positive external count or a separate caller root rules out
finalization. The rooted variant returns the caller's root, including
when a preceding `PyList_GetItemRef` supplied it.

[install_deletion](../implementations/cpython/ListSliceMemory.v)
connects the allocation and failure paths to the same fixed Mem-domain
table and [exception reserve](cpython-recovery.md). It requires the
configured reallocation and free callbacks, the deallocator protocol,
and a resize error relation permitting the selected reserve exception
with unchanged sequence state. [The allocation bound](../implementations/cpython/ListRegion.v)
requires the ticket to certify at most `PY_SSIZE_T_MAX` bytes. CPython
stores the length of the suffix in bytes in a signed local.

[wp_list_clear](../implementations/cpython/ListClear.v) covers the
internal clear helper for any initialized pointer array, including an
empty list with or without storage. The full CPython API additionally
exports [PyList_Clear](../implementations/cpython/ListClearPublic.v).
[wp_clear_runtime](../implementations/cpython/ListClearApi.v) uses
[detached roots](../theories/Iris/SequenceClear.v) for each old
occurrence, including aliases and self-edges. It preserves the incoming
exception indicator and returns the actual world after the reverse
release sequence. [ListClearDrops.v](../implementations/cpython/ListClearDrops.v)
connects this loop to the shared Iris drain binding. Reentrant callbacks
can repopulate the list before the old allocation is freed.

The `listslice` and `listclear` extraction modes check declarations
against the pinned source and match two exact loop shapes that RefinedC
cannot translate directly. The replacement loop moves both updates
from a comma expression to the end of its body in the same order.
The deletion proof skips that body. The clear loop moves the decrement
in `while (--i >= 0)` to immediately before each test, including the
last test at −1. Neither loop contains a `continue`. The generator checks
native object bytes before and after each expansion. The proofs concern
the resulting Caesium bodies.

## Sequence repetition

[RepeatDispatch.v](../implementations/cpython/RepeatDispatch.v) follows
`PySequence_Repeat` and `PySequence_InPlaceRepeat` through the sequence
table to a supplied slot, including the fallback to `sq_repeat` when
`sq_inplace_repeat` is absent. The slot receives the fields used for
dispatch. The `listrepeat` generator checks the offsets of both slots
and of the two numeric multiplication fields. It materializes the
compile-time numeric offsets and renames one shadowed local in the
in-place dispatcher. Both adaptations pass a native object check.
These proofs stop before the numeric fallback if both slots are absent.

[wp_PySequence_InPlaceRepeat_list](../implementations/cpython/ListRepeatRuntime.v)
links the public call on an exact mutable list to the extracted
`list_inplace_repeat` and `list_inplace_repeat_lock_held`. Its result is
the [C API sequence postcondition](../theories/CAPI/Sequence.v) for
[product_ops](../theories/Runtime/SequenceDispatch.v).
[ListRepeatClients.v](../implementations/cpython/ListRepeatClients.v)
proves this result through the generated `client_irepeat` and derives
separate clear and positive-count postconditions.

* An empty input or multiplier one returns a new root for the receiver.
* A nonempty input and nonpositive multiplier use the extracted
  [clear loop](../implementations/cpython/ListRepeatClear.v). The proof
  returns a root after all callbacks, with the list in the resulting
  world. The same memory and release assumptions as clear apply here.
* A positive product above the signed size limit is detected by the
  original division guard. The row stays unchanged and the result is
  null with an allocation exception. [ListRepeatReserve.v](../implementations/cpython/ListRepeatReserve.v)
  supplies the error service from the interpreter reserve.
* On the remaining branch, [ListRepeatGrow.v](../implementations/cpython/ListRepeatGrow.v)
  runs `list_resize`, including its capacity and byte limit checks.
  A failed reallocation leaves the original buffer intact. On success
  the proof reads the new `ob_item`, walks the original elements in
  order and calls `_Py_RefcntAdd(item, n-1)` for each occurrence. It
  then runs [`_Py_memory_repeat`](../implementations/cpython/RepeatMemory.v)
  to duplicate the initialized pointer bytes, doubling each time up
  to a possibly shorter final copy. The `memcpy` callee is the
  [Caesium model](../implementations/cpython/MemCopyModel.v).

[repeat_services_reserved](../implementations/cpython/ListRepeatServices.v)
uses the CPython `PyMem_Realloc` and `PyErr_NoMemory` proofs. It takes
the installed allocator callback, the interpreter's exception reserve
and the clear services as inputs. The block ticket bounds the byte
length of existing allocations by `PY_SSIZE_T_MAX`, including when the
capacity check skips reallocation. For calls known to avoid growth,
[wp_PySequence_InPlaceRepeat_early](../implementations/cpython/ListRepeatApi.v)
needs neither this bound nor a budget for extra edges.

### How the count bound enters

[RefcntAdd.v](../implementations/cpython/RefcntAdd.v) verifies the
extracted `_Py_RefcntAdd` helper. A mortal count requires exclusive
access to the eight-byte field and a representable signed sum. The
helper performs no saturation or overflow check on this addition.
An immortal count bypasses the store. The signed guard proof covers
low words below `2^31`. The full-range proof and the repetition loop
use the checked [sign-bit specialization](reference-counts.md).

[BulkCounts.v](../implementations/cpython/BulkCounts.v) supplies a
sufficient arithmetic condition for the current `count_matches` relation,
which keeps the high four bytes zero. For each object occurring in
the list, let `before` count references from outside the represented
heap, incoming heap edges and client roots. Let `extra` be its number
of occurrences times `n-1`. The proof requires either
`before + extra ≤ 2^31` or `before ≥ 2^32 - 1`. In the latter case
the representation already forces an all-ones low word. This is a
hypothesis of the proof. CPython checks the length product and the
allocation size and never tests this count budget. The hypothesis is
needed only for `n > 1` and a requested byte length that fits.

[ListRepeatCommit.v](../implementations/cpython/ListRepeatCommit.v)
turns the added counts into the extra edges of the published list,
then creates a separate root for the returned reference. Repeated
elements and references to the list itself are allowed.

## In-place concatenation

[ConcatDispatch.v](../implementations/cpython/ConcatDispatch.v) follows
`PySequence_Concat` and `PySequence_InPlaceConcat` through the selected
sequence slot. A missing in-place slot falls back to `sq_concat`. The
numeric fallback remains outside these theorems. Both concatenation and
repetition share the [slot probe and invocation](../implementations/cpython/SequenceProbe.v).
The `listconcat` generator validates field offsets, including the
`nb_add` and `nb_inplace_add` fallback offsets, and checks the native
object code after materializing those constants and renaming shadowed
locals. The dictionary-view branch's `dv_dict` offset is validated even
though the proof does not enter that branch.

[ListExtend.v](../implementations/cpython/ListExtend.v) checks the
receiver and iterable addresses before testing their types, as in
`_list_extend`. When the addresses are equal, CPython calls
`list_inplace_repeat_lock_held(self, 2)`. The
[self-extension proof](../implementations/cpython/ListConcatSelf.v)
uses the same checked repetition implementation described above.
[ListConcatModel.v](../implementations/cpython/ListConcatModel.v)
proves that the two operations agree on both success and failure for
an exact list. [wp_client_iconcat_self_rows](../implementations/cpython/ListConcatClients.v)
follows the generated caller with a single handle for both arguments.
On success the published list contains two copies of its old elements
and the caller receives an additional root for the list. The same count
bound as repetition with multiplier two applies.

### Distinct exact sources

For distinct list objects the
[address proof](../implementations/cpython/ListExtendAccess.v)
derives the failed identity test from disjoint upper count words.
The same proof supplies the class addresses for both type tests.
[wp_extend_exact_rows](../implementations/cpython/ListExtendPath.v)
follows `_list_extend` to `list_extend_lock_held`, then `PySequence_Fast`,
`list_extend_fast` and the final `Py_DECREF`. A caller-owned source root
or a resident with a positive outside count protects that temporary
release. The caller gets the protection back, including on failure.

[wp_client_iconcat_lists_rows](../implementations/cpython/ListConcatPairClients.v)
covers both identity branches through the generated `client_iconcat`.
The distinct branch uses the ordinary `_Py_NewRef` increment for each
copied pointer. This handles duplicates, cycles and saturation without a
bulk-increment budget. The [count proof](../implementations/cpython/ListExtendCounts.v)
moves these increments into the graph edges for the appended suffix.
The list slot returns a new root for the receiver on success. Only
the nonempty source path can raise an allocation failure.

[wp_PyList_Extend_exact](../implementations/cpython/ListExtendApi.v)
also covers a distinct exact tuple source. The CPython-specific wrapper
passes through the integer status of `_list_extend` and adds no return
root. The tuple case takes a [readable view](../implementations/cpython/ListExtendView.v)
of its header and inline items as a separate argument and restores
that view. For a list source [the loan](../implementations/cpython/ListExtendLoan.v)
comes from the other published row. The proof never requires the
elements of either source to be distinct from one another or from
the receiver.

[The copy proof](../implementations/cpython/ListExtendFast.v) splits
on the source length before reading the destination. An empty source
needs no allocation. For nonempty sources the concrete pointer arrays
bound both lengths by half the signed maximum, since each array element
uses eight bytes. This justifies the signed sum and the addition of one
in [list_preallocate_exact](../implementations/cpython/ListPreallocate.v).
A null destination array takes that even-capacity preallocation path.
An existing array takes [list_resize](../implementations/cpython/ListResize.v).
Both paths check the byte count before multiplication. On failure the
old row and backing block are preserved and the runtime reports
`MemoryError`. [extend_from_services](../implementations/cpython/ListExtendServices.v)
discharges allocation and reporting via the checked `PyMem_Malloc`,
`PyMem_Realloc` and `PyErr_NoMemory` bodies, with callbacks installed
in a single Mem-domain table and an initialized exception reserve.
The `listextend` extraction checks CPython declarations and represents
the iterable diagnostic by a location. The exact fast paths never read
the literal.

### Fast sequence access

[wp_PySequence_Fast_exact](../implementations/cpython/SequenceFast.v)
verifies the exact-list and exact-tuple branches. They use
`Py_IS_TYPE` and then retain the input. The first positive comparison
short-circuits the second and both paths leave the message unread.
[ListFast.v](../implementations/cpython/ListFast.v) supplies the fields,
count update and new logical root for a represented exact list.
[SequenceFastClients.v](../implementations/cpython/SequenceFastClients.v)
links the generated `client_fast` and `client_fast_twice` to those
bodies. The second client's final root protects the result while
`Py_DecRef` releases the intermediate reference. The latter proof
needs no assumption about a deallocator. The iterator conversion and
replacement of a failed iteration diagnostic remain separate paths.

## Sequence list conversion

The `listcollect` extraction includes `PySequence_List`, `_PyList_Extend`
and `list_extend`. It checks function types in both CPython translation
units and the projected unit. [ListCollect.v](../implementations/cpython/ListCollect.v)
verifies the public control flow, including a separate null-input path
which forwards to `null_error`.

[wp_PySequence_List_exact](../implementations/cpython/ListCollectApi.v)
links the non-null conversion to the preceding exact-list and exact-tuple
extension proofs. The temporary starts with the actual `PyList_New(0)`
body. [ListCollectEmpty.v](../implementations/cpython/ListCollectEmpty.v)
uses the free-list or GC storage supply and tracking obligations from
private construction below. This call cannot reach element allocation
or a negative-size diagnostic. It publishes an empty row with a fresh
identity and its own root. When initial allocation fails, the resulting
world must still have a hole in every private list. This condition lets
us restore the public representation.

[The method wrapper](../implementations/cpython/ListExtendMethod.v)
returns `None` on success. [ListCollectDrop.v](../implementations/cpython/ListCollectDrop.v)
verifies the subsequent decrement with the immortal-bit check, using a
share of the saturated low count for `None` and the upper word from
the heap. This also permits `None` among the copied elements. If
extension fails the decrement instead consumes the still-empty list's
root. A last-reference call to `_Py_Dealloc` requires the explicit
`list_finalizer` service. The release relation permits leaving the
world unchanged and preserves the pending exception.

[The collection model](../implementations/cpython/ListCollectModel.v)
retains both failure paths and records the fresh public row on success.
[wp_client_sequence_list_rows](../implementations/cpython/ListCollectClients.v)
specializes the generated `client_sequence_list` to this model.
[wp_client_snapshot_at](../implementations/cpython/ListSnapshotClients.v)
follows the generated `client_snapshot_at` through the same conversion,
`PyList_GetItemRef` and `Py_DecRef`. [Freshness](../implementations/cpython/ListSnapshot.v)
excludes the temporary from the preexisting resident objects, so
its handle returns an owned root for cleanup. A successful read keeps
its own reference across that cleanup. On a miss, cleanup runs with
the index exception pending. The in-bounds specialization needs no
index-error service or unsigned guard adapter and still admits initial
allocation and extension failures.

[Tuple conversion](cpython-tuple.md) shares the element copy loop and
links the sequence conversions in the two-call `client_remaining_list`.

## Private construction

[wp_PyList_New](../implementations/cpython/ListNewApi.v) proves
`CAPI.Construction.create_spec` from the extracted public body for every
signed length. A negative size calls the internal diagnostic with the
checked filename and line. The [free-list proof](../implementations/cpython/ListFreelist.v)
follows the active thread to its interpreter and list cache. A positive
count selects slot `numfree - 1` and decrements the count. An empty or
disabled cache requests a new GC object. The `listnew` extraction checks
the projected layouts against the pinned build, including the 80
cached pointers, signed count and interpreter-relative offset.

[The two source paths](../implementations/cpython/ListBuilderSource.v)
use the extracted `_Py_NewReference` and `_PyObject_GC_New` respectively.
The latter requires the plain GC layout with a 16-byte prefix and
40-byte body. A length of zero stores a null item pointer. A positive
length calls `PyMem_Calloc(n, 8)` through the fixed Mem-domain allocator
table. [ListBuilderTrack.v](../implementations/cpython/ListBuilderTrack.v)
links success to the extracted generation append. On allocation failure,
the proof joins both halves of the count word and follows `Py_DECREF`
through its zero store. The deallocator receives an untracked object with
a null item array and no initialized size or capacity guarantee. Only
after it returns does CPython call `PyErr_NoMemory`.

[wp_PyList_Fill](../implementations/cpython/ListFill.v) proves
`CAPI.Construction.fill_spec` using the same `PyList_SetItem` body as
published replacement. [The private slot encoding](../implementations/cpython/ListVacant.v)
distinguishes eight zero bytes from a stored pointer with provenance.
The load carries the exact previous bytes to `Py_XDECREF`, so a hole
requires no owned reference. Real items exchange roots and graph edges
before the drop. [The count proof](../implementations/cpython/ListFillCounts.v)
works for arbitrary holes, repeated values and self-references.

[ListBuilderClients.v](../implementations/cpython/ListBuilderClients.v)
connects the generated creation, fill and singleton wrappers to these
implementations, including the singleton's `Py_NewRef`. The linked proofs
use [registration](../implementations/cpython/ListBuilderRegister.v) and
[installation](../implementations/cpython/ListBuilderInstall.v) in the
sequence store. The supplied runtime resources must expose allocator
callbacks, cache and generation cells, a fresh identity, a saturated
list class, disabled tracing, and the exception and deallocation
services. The full fill contract uses the unsigned index specialization.
The original guard also has a separate theorem for nonnegative indices.

[Publication](../implementations/cpython/ListBuilderPublish.v) offers two
conclusions. The C API view recovers the caller's root and complete contents
in the current world. The stronger `publish_list_storage` update also
transfers the header and entire initialized array into the mutable public
list representation. It requires every other private list to still have a
hole, since the public representation accounts for every completed list.

## Scope

The `listappend` mode of the [generator](../scripts/generate-cpython-runtime)
extracts the GIL build of `Objects/listobject.c` and its inline helpers,
including the empty `ensure_shared_on_resize`. It checks the function
types and the offsets of `ob_size`, `ob_item` and `allocated` against
the pinned headers. It removes checked assertions disabled by `NDEBUG`
and represents the filename literal by an external location. Valid list
and item arguments exclude the diagnostic referencing that literal.

The remaining allocation obligation is the callback installed in the
fixed Mem-domain table, including pointer alignment, prefix preservation
and preservation of the original block on failure. The recovery theorem
starts with a clear indicator and the initialized
[exception reserve](cpython-recovery.md). General slice replacement,
multi-item slice deletion, extension from arbitrary iterators and concurrent list access
need separate proofs.
