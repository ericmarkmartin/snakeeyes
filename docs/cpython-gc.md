# CPython GC allocation and tracking

[GCFunctionAlloc.v](../implementations/cpython/GCFunctionAlloc.v)
proves `wp_create_echo_alloc` for the generated `client_method` and
`client_direct` calls. The first constructs a `METH_O` builtin. On
success, the second retrieves its code and receiver and calls the
registered echo callback. The caller gets a new root for the argument
and keeps the builtin view. Allocation failure returns null with the
specified pending exception. The theorem links the
[C function proofs](cpython-c-functions.md) to the allocation and
tracking code in CPython 3.13.15. The stronger
[allocation dispatch theorem](cpython-memory.md) also links
`PyObject_Malloc` to a configured object allocator callback.

## One contiguous allocation

| Object | GC header | Object bytes | Request to `PyObject_Malloc` |
| --- | ---: | ---: | ---: |
| Ordinary C function | 16 | 56 | 72 |
| C method with defining class | 16 | 64 | 80 |

[GCType.v](../implementations/cpython/GCType.v) and
[GCPreHeader.v](../implementations/cpython/GCPreHeader.v) follow
`tp_basicsize` and the flag tests. The preheader calculation handles
each combination of the GC and managed-field flags.
[GCNew.v](../implementations/cpython/GCNew.v) specializes
`_PyObject_GC_New` to GC types without managed fields or inline values.
Their preheader is exactly two pointer-sized words.

[GCAlloc.v](../implementations/cpython/GCAlloc.v) proves `gc_alloc`
for this preheader and an arbitrary unsigned basic size. It reads the
current thread and checks for overflow before requesting memory. On
overflow or a null result, it calls `_PyErr_NoMemory` with that thread.
On success it writes two null pointers at the start of the block, adds
the preheader size and calls `_PyObject_GC_Link`.
[GCMalloc.v](../implementations/cpython/GCMalloc.v) establishes that
`_PyObject_MallocWithType` forwards the computed size and returns the
raw allocator's result on this build.

[GCAllocRaw.v](../implementations/cpython/GCAllocRaw.v) derives bounds,
alignment and field permissions for both object layouts from a single
writable range aligned for pointers. Its `function_memory` proof splits
the bytes into the GC header, reference count, type pointer, five
ordinary fields and the optional class field. No initial byte values
are required. [GCAllocLink.v](../implementations/cpython/GCAllocLink.v)
combines that split with the two stores and the GC link operation.

## Two distinct changes to GC state

1. [GCLink.v](../implementations/cpython/GCLink.v) proves
   `_PyObject_GC_Link`. It writes zero to both GC words and increments
   the generation-zero allocation count. The increment must fit in a
   signed C `int`. The new count must strictly exceed the threshold
   before the code checks whether GC is enabled and the threshold is
   nonzero. [GCScheduling.v](../implementations/cpython/GCScheduling.v)
   follows the short circuits through the relaxed `collecting` load,
   the exception query and the scheduling call. `wp_link_quiet`
   requires no contracts for these three calls when the new count is at
   or below the threshold, GC is disabled, or the threshold is zero.
2. [GCTrack.v](../implementations/cpython/GCTrack.v) proves
   `_PyObject_GC_TRACK` after the object fields have been initialized.
   `wp_track_append` extends a generation list of arbitrary length by
   exactly this object. The empty case uses the sentinel as both head
   and tail. The two fields updated on that sentinel are disjoint.

Between these steps, [GCHeader.v](../implementations/cpython/GCHeader.v)
proves the type write and the increment of the type reference.
[GCReference.v](../implementations/cpython/GCReference.v) proves the
full-width count initialization to one and the check that reference
tracing is disabled. [GCFunction.v](../implementations/cpython/GCFunction.v)
keeps the high half of the fresh count separate and obtains a share
of the static type's saturated low count. The constructor retains
the arguments and writes the payload before tracking.
[GCFunctionTrack.v](../implementations/cpython/GCFunctionTrack.v)
uses the list proof and returns the resulting count resources for
publication in the object graph.

The physical interpretation uses the current thread's TLS cell,
`tstate->interp`, and `interp->gc.generation0`. The final theorem
identifies that pointer with `interp->gc.generations[0].head`.
[GCLinks.v](../implementations/cpython/GCLinks.v) records integer values
and pointer provenance for direct casts. That permits a later insertion
to recover the old tail from the sentinel, with liveness provided by its
forward cell. A node's masked back-link has a numeric address and two
flag bits. The proof makes no claim that casting this masked value back
to a pointer recovers provenance.

## Public tracking and object queries

[GCParticipation.v](../implementations/cpython/GCParticipation.v)
verifies `PyObject_IS_GC` and the internal inquiry. An object without
`Py_TPFLAGS_HAVE_GC` needs no slot or preheader access. With that flag
set, an absent `tp_is_gc` means true. A present slot can run arbitrary
code satisfying its protocol. The proof restores the borrowed type,
flags and slot fields before invoking it. Every nonzero result counts
as true.

[GCObserveBits.v](../implementations/cpython/GCObserveBits.v) and
[GCObserve.v](../implementations/cpython/GCObserve.v) prove
`PyObject_GC_IsTracked` and `PyObject_GC_IsFinalized`. Only a positive
inquiry opens the preheader. The former tests the next word against
zero, the latter reads the low bit of the previous word.
[GCObserveApi.v](../implementations/cpython/GCObserveApi.v) derives the
shared observation contract for each generated client. The heap view
must relate the chosen word to the model **after** the inquiry. This
allows a callback to change the answer.

[GCTrackPublic.v](../implementations/cpython/GCTrackPublic.v)
proves that `PyObject_GC_Track` on a fresh preheader appends to a
generation of any length. The public guard rules out Track on an
already tracked object, which reaches a fatal diagnostic. The
extractor checks the diagnostic signature and projects its literal
data and implicit function-name array to external constants. Those
arguments are never evaluated on the proved path. A repeated
`PyObject_GC_UnTrack` exits without invoking the internal remover.

[GCSubject.v](../implementations/cpython/GCSubject.v) supplies a
concrete model for a single unfinalized object with a static type,
the GC feature flag and no inquiry callback. Its runtime owns the
thread and interpreter context, the generation boundary links and the
two object preheader words. A separate token represents permission to
link the fully initialized object. `wp_subject_link_read` executes the
generated Track client followed by either observation client. It
derives tracked = 1 from the live sentinel address and finalized = 0
from the old tail's alignment. The model keeps the rest of the list,
switches and pending exception unchanged.

## Removing an unflagged object

[GCUnlinkSteps.v](../implementations/cpython/GCUnlinkSteps.v)
proves the common steps of `gc_list_remove` and
`_PyObject_GC_UNTRACK`. The proof needs only the two words of the
object and one neighboring word on each side. It reads both neighbors,
joins them, and clears the object's forward link.
[GCUnlink.v](../implementations/cpython/GCUnlink.v) proves the
additional update of the object's previous word on UnTrack. This path
uses direct casts for **unflagged** back-links as described below. It
works when the two neighbors coincide, including the final removal in
a generation.

[GCRoundtrip.v](../implementations/cpython/GCRoundtrip.v) derives
`tracking_api` for both generated clients with this representation.
`wp_untrack_twice` composes Track, UnTrack, a second UnTrack, and
IsTracked. The last query returns zero. The original generation links
and both zeroed object words are available again. The proof retains
the traversal token, exception and switch state.

## Returning the allocation

[GCDelete.v](../implementations/cpython/GCDelete.v)
verifies `PyObject_GC_Del` with its actual calls to the preheader size
helper, the tracking test, and the current interpreter lookup.
[GCDeleteCount.v](../implementations/cpython/GCDeleteCount.v) proves
that the generation-zero count decreases by one only if positive.
Every nonpositive signed input stays unchanged. An increment from a
nonnegative count followed by this decrement restores the original
value.

[GCDeleteBlock.v](../implementations/cpython/GCDeleteBlock.v)
reassembles the allocation from the optional 16 managed bytes, both
GC words, the full reference count and type pointer, and the remaining
object bytes. The allocator ticket covers their exact combined extent
from the preheader base. The proof places no restriction on the
payload size. [GCDeleteMemory.v](../implementations/cpython/GCDeleteMemory.v)
handles an arbitrary previous word when the object is untracked,
including an already finalized object. A separate theorem covers the
defensive linked-object branch using the unflagged removal proof.

[GCDeleteApi.v](../implementations/cpython/GCDeleteApi.v) links the
generated deletion client to the untracked case in a single-object
model. `wp_delete_client_raw` follows the call through `PyObject_Free`
and the configured `_PyMem_RawFree` callback to the C library free
contract. The public contract still requires the untracked state and a
teardown token. This proof consumes the bytes and ticket after the
caller has drained the object. It does not run a destructor, release
the object's children or establish that a client may discard a live
reference.

## Scheduling and the exception indicator

[GCAtomic.v](../implementations/cpython/GCAtomic.v) proves a
specialization for a thread with exclusive ownership of the relevant
atomic state. `wp_link_atomic` uses the existing
[exception indicator proof](../implementations/cpython/Indicator.v)
to query the actual pending exception. It preserves this indicator and
the collecting flag. The result sets bit 4 of `tstate->eval_breaker`
exactly when the three ordinary guards pass, the collector is idle and
the indicator is clear. Other bits are preserved.

[GCSchedule.v](../implementations/cpython/GCSchedule.v) proves
`_Py_ScheduleGC`. It tests the bit with a relaxed load and performs
a sequentially consistent fetch-or only when the bit was clear.
[GCBreaker.v](../implementations/cpython/GCBreaker.v) verifies both
inline helpers. The three compiler atomic operations, including the
relaxed read of `collecting`, have explicit external contracts.
`allocating_scheduler` supplies the corresponding continuation in
`method_malloc`. The exclusive specialization assumes no interfering
updates. The more general helper proofs take the observed load result
and a separate continuation for the conditional store.

## Public GC controls

[GCControl.v](../implementations/cpython/GCControl.v) verifies
`PyGC_Enable`, `PyGC_Disable` and `PyGC_IsEnabled` through
`get_gc_state`, the interpreter and thread accessors. Each returns the
previous setting. The two mutators overwrite the same field that
allocation checks when scheduling a collection. The proofs meet the
[GC contracts](../theories/CAPI/GC.v) and link the generated
[control clients](../examples/gc/).

[GCCollect.v](../implementations/cpython/GCCollect.v) verifies the
public `PyGC_Collect` driver. When disabled it returns zero immediately.
When enabled it saves the exact pending exception reference, clears
the indicator, invokes `gc_collect_main` for generation 2 with the
manual reason, and restores the saved reference. The internal
`gc_collect_main` contract requires a clear indicator on entry and
return. Recursive requests must return zero unchanged. Otherwise the
contract accounts for reclaimed and uncollectable objects, allows
callbacks to change the enabled setting and specifies the resulting
world via the supplied cycle relation.

[GCPause.v](../implementations/cpython/GCPause.v) proves the whole
`client_paused_collect` path starting with either setting. The client
disables collection, asks to collect, conditionally reenables it and
returns the original setting. `wp_pause_physical` needs only the switch,
thread and interpreter fields and the code it reaches.
`wp_pause_reserved` uses the allocation controls and exception reserve
from [out-of-memory recovery](cpython-recovery.md). Both proofs avoid
the internal collection contract entirely.

## Extraction and remaining obligations

The `gcnew`, `gcalloc`, `gctrack`, `gcschedule`, `gccontrol`,
`gcobserve`, `gcunlink` and `gcdelete` modes of
[generate-cpython-runtime](../scripts/generate-cpython-runtime) extract
the preprocessed bodies from the pinned headers, `Objects/object.c`,
`Objects/abstract.c` and `Python/gc.c`. Native compile-time tests check projected layouts,
prototypes and the GC flag constants. The generator checks and drops
the disabled assertion expressions. It also checks the exact atomic
wrapper bodies, memory order constants and scheduling bit.

The original `_PyGCHead_SET_PREV` contains the constant
`~(((uintptr_t) -1) << (2))`. Caesium's integer cast cannot produce
the out-of-range unsigned value from signed -1. The generator retains
the original translation and emits a separately named specialization
with this one constant folded to `3UL`.
[GCSetLinks.v](../implementations/cpython/GCSetLinks.v) proves the mask
value under 64-bit modular arithmetic and verifies the specialized
setter. The generator checks the exact occurrence, type and value, then
compares optimized native object files with both the setter and its
tracking caller forced into the output. This comparison is a build
check. The proof uses the specialized entry explicitly.

A second obstacle concerns unlinking. Caesium's integer bitwise
operations produce numbers without the provenance required by the
later pointer cast. The `gcunlink` mode retains the original previous
link getter and setter and generates two separately named direct-cast
variants. Each simplifies just one expression under the condition
`(_gc_prev & 3UL) == 0`. The generator checks the exact source
expression and compares optimized native object code for the two
helpers under this condition.
[GCPlainLinks.v](../implementations/cpython/GCPlainLinks.v) proves
the numeric equalities and verifies both variants. The insertion and
removal proofs establish the condition from a fresh word or a
neighbor's alignment. The proof requires pointer provenance from
direct casts throughout this path. It does not prove that masked
integer arithmetic preserves provenance or handle removal with either
flag set.

`raw_function_allocator` requires the actual type data, the raw memory
request and failure contracts, and a correspondence between fresh
storage and a new logical identity with no outside references. It
requires the class and heap facts needed to resume the program after
the request. `wp_create_echo_dispatch` derives the memory request from
a configured callback and a separate obligation for allocation failure.
The conditional scheduler contract can use the exclusive atomic
specialization above or another implementation of those services.
The function table, initial thread and interpreter representation,
exclusive list and counter resources, static types, disabled reference
tracer and registered method remain premises. The proof covers the
pinned GIL build. The [reserve proof](cpython-recovery.md) supplies
out-of-memory recovery for a single ordinary constructor call and
derives a fresh identity from exclusive ownership of the count. The
allocator backend, collection and destruction remain separate
obligations.
