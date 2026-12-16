# CPython tuple conversion

The [tuplecollect extraction](../scripts/generate-cpython-runtime) takes
`PySequence_Tuple`, `PyList_AsTuple`, `_PyTuple_FromArray`, `tuple_alloc`
and `tuple_get_empty` from the pinned CPython sources. It checks function
types, the layouts of all accessed fields and the two diagnostic sites.
The filenames used by `_PyErr_BadInternalCall` are external locations.
The layout checks include the nested `_PyRuntime` singleton at offset
88320, an inline array starting at offset 24 in a tuple and the list
pointer field at offset 24.

## Dispatch and direct conversion

[SequenceTuple.v](../implementations/cpython/SequenceTuple.v)
verifies both exact-class branches of `PySequence_Tuple`. A tuple
returns immediately through `_Py_NewRef`. A list delegates to
`PyList_AsTuple`. The separate null-input proof calls `null_error`.
The generated function includes the iterator path. Its resize
expression triggers a RefinedC evaluation-order warning and is
unreachable in these proofs. Arbitrary iterable and subclass iteration
remain open.

[ListAsTuple.v](../implementations/cpython/ListAsTuple.v) covers a
different class check. A direct `PyList_AsTuple` call accepts list
subclasses with the list feature bit, even when iteration is
overridden. The implementation loads `ob_item` and `ob_size` directly.
[TupleListApi.v](../implementations/cpython/TupleListApi.v) obtains
these fields from a stored list and loans its pointer array. The proof
keeps that array separate throughout allocation, so the pointer captured
before allocation remains valid when the copying loop reads it.

## Empty and nonempty inputs

For an empty list, [tuple_get_empty](../implementations/cpython/TupleArrayFrame.v)
computes the singleton address through the nested CPython global.
[TupleResult.v](../implementations/cpython/TupleResult.v) requires an
existing exact empty tuple at that address and a share of its saturated
count. It issues a logical root without incrementing a physical word.
This path has no allocator or tracking obligation.

[TupleAlloc.v](../implementations/cpython/TupleAlloc.v) verifies the
allocation branch for a nonempty source. The size-specific free list
is checked first. A cache miss reaches the [size check](../implementations/cpython/TupleLimit.v).
The bound is `(PY_SSIZE_T_MAX - 24) / 8` because `sizeof(PyTupleObject)`
already includes one pointer. The arithmetic proof shows equivalence to
`24 + 8 * n <= PY_SSIZE_T_MAX`. An oversized request calls
`PyErr_NoMemory`. A fitting request calls `_PyObject_GC_NewVar`.
A separate negative-size branch in the allocator calls the internal
diagnostic. A valid list cannot take that branch.

[TupleArray.v](../implementations/cpython/TupleArray.v) uses a
[shared loop proof](../implementations/cpython/ArrayCopy.v). Both
`list_extend_fast` and `_PyTuple_FromArray` satisfy all three block
equations after stack substitution. Each iteration reads one source
pointer, calls `_Py_NewRef`, stores the result and increments a signed
index. [TupleSlots.v](../implementations/cpython/TupleSlots.v) uses
the initialized prefix and remaining inline cells. The list instance
uses the allocated block and its spare capacity. The tuple body calls
`_PyObject_GC_TRACK` after filling every slot.

## Ownership and client proofs

[TupleCounts.v](../implementations/cpython/TupleCounts.v) and
[TupleCommit.v](../implementations/cpython/TupleCommit.v) transfer
the counted references into graph edges with their exact multiplicities.
A new object starts with one count, no external references, a fresh
identity and a saturated static tuple class. A nonempty copy returns
a root, a publication token and the physical tuple fields alongside the
updated list runtime. [TupleCollectModel.v](../implementations/cpython/TupleCollectModel.v)
specializes the collection model to the direct list copy, singleton
and exact-tuple reuse paths.

[TupleDispatchApi.v](../implementations/cpython/TupleDispatchApi.v)
proves the public collection result using physical type checks. Live
class headers establish pointer validity. The distinct upper count
words rule out equal addresses for different classes. The reuse branch
only needs the source tuple's class field and reference-count machinery.

[TupleClients.v](../implementations/cpython/TupleClients.v) links the
generated `client_list_tuple` and `client_sequence_tuple` wrappers.
[TupleRemaining.v](../implementations/cpython/TupleRemaining.v) follows
`client_remaining_list` on an exact tuple. It retains that same object,
copies its elements into a new list through the [list conversion](cpython-list.md#sequence-list-conversion),
then releases the temporary. A caller's root or a protected resident
prevents finalization of that temporary, including when list creation
fails. The resulting list conversion effect implies the general
two-call `remaining` relation.

## Allocation boundary

[TupleSupply.v](../implementations/cpython/TupleSupply.v) separates
the free-list, variable-sized GC allocation, memory-error and tracking
obligations. The supplied storage includes a writable array, initialized
header and the collector resources needed to track the new tuple.
On failure the pending exception and reserve may change, while the
sequence world stays unchanged. The proofs target the pinned GIL build.

[TuplePool.v](../implementations/cpython/TuplePool.v) follows the
actual `maybe_freelist_pop` control flow after looking up the interpreter
through thread-local storage. Sizes 1 through 20 index the 20 head
pointers and 20 signed counts. Zero and larger sizes return a cache
miss without reading a bucket. A nonempty bucket stores the next
pointer in the first element of its head tuple. The proof reads that
link, installs it as the head, decrements the counter and calls
`_Py_NewReference`. The checked layout places the tuple cache 16 bytes
into the same interpreter freelists object used by the list proofs.

The `tuplefree` mode of the
[CPython generator](../scripts/generate-cpython-runtime) extracts
`maybe_freelist_push` and `tupledealloc`. It checks the thread's
recursion and deferred-deletion fields, the empty tuple singleton,
type slots and bucket layout against the pinned headers. For the C
frontend it spells out the loop's pre-decrement and makes the pointer
test in the trashcan guard explicit. The generator forces emission of
the private destructor and compares optimized native code across these
two edits.

[TuplePoolPush.v](../implementations/cpython/TuplePoolPush.v) proves
the insertion decision against that translation. Zero and sizes over
20 bypass the counter read. For a supported size, a negative counter
disables caching and a counter of at least 2000 leaves the bucket full.
Only a counter in range reaches the exact-type test. Rejection returns
zero and keeps the old head and slot zero untouched. On success the
[write proof](../implementations/cpython/TuplePushWrite.v) moves the
old head into slot zero, writes the tuple address to the head and
increments the counter. The link carries no Python ownership. The
rules work with a read share or full ownership of the type and size.

[TupleFree.v](../implementations/cpython/TupleFree.v) proves
`tupledealloc` for positive sizes when the remaining C recursion
budget exceeds 50 and the deferred-deletion list is empty on exit.
It calls the untracking operation, checks the attached thread and
decrements the budget before visiting the elements. The
[loop proof](../implementations/cpython/TupleFreeLoop.v) calls
`Py_XDECREF` from the last slot back to slot zero, including holes.
A destructor can reenter the runtime and change the thread or cache.
The continuation supplies the resources for the next step. Only the
private tuple slots and size read permission stay out of reach.

After the last element, the [storage rule](../implementations/cpython/TupleFreeStorage.v)
tries the cache. A zero result causes a fresh lookup of `tp_free` and
transfers the storage to that callback. Both branches restore the
recursion counter without reading the disposed tuple. The general rule
takes contracts for untracking, element release, cache insertion and
the selected free slot. Deferral and draining a pending chain are
outside this rule.

[TupleRollback.v](../implementations/cpython/TupleRollback.v) closes
these calls for an unpublished, exact tuple with all slots still
`NULL`. It starts at `Py_DecRef` with count one. The signed immortality
check, full-width decrement, `_Py_Dealloc` dispatch, untracking, each
null release, and the final cache write use the extracted bodies.
The tracer is disabled. With a size in 1–20 and a bucket count in
0–1999, this path returns an untracked cache entry and leaves the
exception indicator available to the caller throughout.

[TupleObtain.v](../implementations/cpython/TupleObtain.v) proves
`PyTuple_New` can reuse that same entry. It remembers the exact bucket
head and count and returns a private tuple with cleared slots. Both
directions use the clear-flag specialization of GC links, retaining
the previous pointer for removal. The allocated block is reusable with
read permission on its unchanged type and size.

[TupleRecycle.v](../implementations/cpython/TupleRecycle.v) discharges
the reference reset with the extracted helper under the disabled-tracer
condition. A recycled tuple retains its type and size. Its saved link
becomes writable array storage again. A detached object needs a fresh
identity in the active graph, no outside roots and the matching heap
cells. Reusing an address does not assert that a still-live identity
was reallocated.

[TupleGC.v](../implementations/cpython/TupleGC.v) proves the cache-miss
path through `_PyObject_GC_NewVar`, including the extracted variable
size and preheader calculations. A tuple uses a 24-byte variable header
and eight bytes per entry. The `tuple_alloc` overflow check covers that
body. The GC allocator separately checks its 16-byte prefix, so a
count passing the first check can still fail before allocation.

[TupleTracking.v](../implementations/cpython/TupleTracking.v) uses the
extracted GC insertion helper on the initialized tuple. Its previous
link setter uses the [checked mask specialization](cpython-gc.md#extraction-and-remaining-obligations).
The caller supplies a fresh GC prefix and generation data and restores the
collector resources when the generation list has been updated. The
allocator interface still requires evidence for the selected memory
service and for the available cache or miss path. These local proofs
do not establish an invariant over all buckets or a complete
reclamation algorithm.

[TupleReserve.v](../implementations/cpython/TupleReserve.v) lends the
thread state, tracer and generation from the emergency reserve heap.
The oversize case uses the real `PyErr_NoMemory` implementation.
[TupleCachedClients.v](../implementations/cpython/TupleCachedClients.v)
specializes both generated list-to-tuple clients to an occupied bucket.
The caller supplies code entries, the detached tuple cells, a fresh
identity, and the ordinary runtime resources. This path needs no raw
allocator or error routine. The tracking proof restores the reserve
heap with the tuple appended to the generation list. The clients expose
the ordinary collection postcondition, which leaves the selected fresh
address and cache state abstract. The lower pop interface returns the
updated head pointer and count explicitly.

### Cache miss and raw allocation

[TupleRaw.v](../implementations/cpython/TupleRaw.v) splits a single
aligned allocation of `16 + 24 + 8 * n` bytes. It recovers both GC
words, the variable header and exactly `n` inline pointer cells. The
first array element is also the tail of the nominal 32-byte C struct.
The proof owns those bytes once. The allocation ticket still describes
the entire original block.

[TupleMalloc.v](../implementations/cpython/TupleMalloc.v) connects
this split to the CPython Object-domain malloc dispatcher,
`_PyObject_GC_Link` and the [scheduling proof](cpython-gc.md#scheduling-and-the-exception-indicator).
The prefix-overflow and failed-malloc branches use the emergency
exception reserve. They preserve the allocation count and breaker
bits. Successful allocation increments the count, handles scheduling
and produces an untracked prefix. Tracking comes after initialization
and copying.

[TupleFallback.v](../implementations/cpython/TupleFallback.v) covers
a null bucket head for sizes 1 through 20 and the direct miss for
larger positive sizes fitting the tuple body. It lends the same
thread-local cells to the cache lookup and allocator and splits the
disabled-tracer permission for header initialization and recovery.
[TupleAllocatedClients.v](../implementations/cpython/TupleAllocatedClients.v)
links both generated clients to these paths. The direct list wrapper
keeps the stronger physical row result.

The remaining inputs include a fixed allocator table with an aligned
malloc callback, a way to associate the resulting ticket with an
unused graph identity, and the collector and exception resources.
The GC allocation counter must admit one signed 32-bit increment.
The error relation must allow the reserve's selected exception. The
client postconditions retain the graph, reference counts and reserve
heap. The lower memory-service proof exposes the ticket and the
changed collector controls for clients needing those details.

## Reading a published tuple

[TupleReadLoans.v](../implementations/cpython/TupleReadLoans.v) connects
the published sequence row to the inline tuple cells. The row can
belong to a subclass. The caller supplies the tuple feature bit,
the object's class field and a matching share of the published row
and pointer array. A successful read returns that same share. The
publication proves the selected item is live and its physical count
establishes the validity of the pointer.

[TupleReadApi.v](../implementations/cpython/TupleReadApi.v) uses the
extracted `PyTuple_GetItem` signed bounds checks. Negative indices are
out of bounds. The diagnostic path needs the global error data and
the exception setter. A known hit needs neither. The
[generated clients](../implementations/cpython/TupleReadClients.v)
cover both a borrowed result and promotion through `Py_XNewRef`.
On a hit, the latter follows the actual reference helpers down to
`Py_INCREF`, returning the selected address and an additional root.
On a miss, it receives a null pointer and preserves the pending
exception.

[TupleSizeApi.v](../implementations/cpython/TupleSizeApi.v) verifies
the generated `client_tuple_size` on the same physical row. The
stored length establishes the signed bound. The direct C operation
checks the class feature and reads the payload, so a subclass's
overridden length slot never runs.

### Copying, measuring and retaining

[TupleInspect.v](../implementations/cpython/TupleInspect.v) composes
three separately generated C wrappers. After a successful
`client_list_tuple`, it runs `client_tuple_size` on the returned object
and `client_tuple_ref` at a known valid index. The proof keeps the
source handle, the tuple row, the new tuple's root and the promoted
element's root. On allocation failure the original row and pending
exception are available immediately. The sequencing is expressed in
Iris, with each call tied to its own generated C body.

[TupleCacheExact.v](../implementations/cpython/TupleCacheExact.v)
strengthens the populated-cache case to guaranteed success at the
address of the bucket head. The same proof of the extracted bodies
works with an impossible allocation-error relation on this branch.
[Address agreement](../implementations/cpython/ListRuntimeAddresses.v)
shows the runtime only depends on the addresses of live identities.
During this call the proof assigns `NULL` to every unused identity
except the known cache head. The result owns actual tuple storage and
therefore has a non-null address. This identifies the returned object,
after which the original address map applies to the extended graph.

[TupleCacheInspect.v](../implementations/cpython/TupleCacheInspect.v)
carries that identity through the measurement and promotion. This
case requires no malloc, error setter or finalizer.

[TupleCycle.v](../implementations/cpython/TupleCycle.v) applies the
three generated wrappers in sequence to a list that contains itself
twice. Given a caller root for the nonresident list and a ready
two-slot bucket, `wp_cached_self_pair` obtains the exact cached tuple,
measures two elements, and promotes element 1 to a second caller root
for the original list. [TupleAliases.v](../implementations/cpython/TupleAliases.v)
counts the two self-edges, both tuple edges and both roots. The theorem
lends the list's physical low count word with a lower bound of six,
which also covers immortal and saturated counts. Returning the word
allows two calls to the extracted `Py_DecRef` under the checked
immortality specialization. The list remains reachable through the
tuple and both caller roots for the list are gone. The proof keeps the
tuple row and its root. It makes no claim about cycle collection.

## Slicing a published tuple

The `tupleslice` extraction checks the pinned `PyTuple_GetSlice` and
`tupleslice` signatures and the helpers used on both routes.
[TupleSliceDispatch](../implementations/cpython/TupleSliceDispatch.v)
checks for NULL and the tuple feature bit, with an explicit diagnostic
call at `Objects/tupleobject.c:435` on rejection.
[TupleSliceDiagnostic](../implementations/cpython/TupleSliceDiagnostic.v)
links this branch through the generated client and the same
[tuple source-site services](../implementations/cpython/TupleSite.v)
as construction failures. The postcondition exposes the NULL result,
restored receiver fields and installed error, including the precise
message on successful rendering. The formatting service can itself
raise, which can change the world.
[TupleSliceEntry](../implementations/cpython/TupleSliceEntry.v) links the
accepted route through the two extracted bodies. A tuple subclass has
the feature bit and can still fail the subsequent exact-type comparison.

For a tuple of length `n`, CPython computes `lo = max(0, i)` and
`hi = max(lo, min(j, n))`. [TupleSliceSegment](../implementations/cpython/TupleSliceSegment.v)
proves `hi - lo` equals the length of the API's clipped `segment`,
including reversed intervals and starts beyond the end. A complete
normalized span of an exact tuple returns the receiver with an extra
root. A subclass takes the copy path even for a complete span.
[TupleSliceRows](../implementations/cpython/TupleSliceRows.v) proves the
class test from live headers, runs the actual retain or
`_PyTuple_FromArray` path and returns the original array fraction.
The copy uses a reversible loan of the selected cells. Repeated values
are retained once per occurrence. The source row also returns on
allocation failure. The copy route inherits the allocation, tracking
and empty-singleton premises of [TupleResult](../implementations/cpython/TupleResult.v).

The pointer bound matters separately from the count. CPython forms
`a->ob_item + lo` before the callee can branch on zero length.
[TupleSliceCopy](../implementations/cpython/TupleSliceCopy.v) derives
validity for pointer formation when `lo ≤ max(1, n)` from the supplied
row. For positive `n` the one-past pointer at `n` is sufficient, since
the copy reads no cells there. For `n = 0`, the proof requires the full
32-byte tuple layout with its declared `ob_item[1]`, which also justifies
an offset of one. Greater offsets require independent evidence that
the computed pointer lies within or one past the allocation in Caesium.
An empty interval alone cannot establish it. The native checks use
starts at or below the logical end.

[TupleSliceModel](../implementations/cpython/TupleSliceModel.v) connects
the implementation result to `slice_get` with `storage_arrays` and
`tuple_materialized`. For an exact empty receiver and a negative stop,
the normalized span can be full while the generic relation uses its
empty-copy clause. The refinement assumes that an exact empty receiver
is the canonical singleton. [TupleSliceClients](../implementations/cpython/TupleSliceClients.v)
links the generated Stable ABI `client_tuple_slice` to that postcondition
for the stated bounds. Its separate reuse theorem needs neither the
singleton premise nor allocation services. Its copy theorem exposes
the full output row, singleton or failure resources.

[TupleSliceStorage](../implementations/cpython/TupleSliceStorage.v)
gives three concrete instances. A nonempty free-list bucket fixes the
returned identity to the address in its head cell. The proof preserves
the source tuple's type and every item address while switching to the
temporary address map. A miss at a fitting size uses the same verified
allocation and reserve paths as a list conversion. Both routes share
[TupleArraySupply](../implementations/cpython/TupleArraySupply.v). A
positive selected length proves the necessary source bound for either
route. The empty-copy theorem retains the explicit address precondition
and needs only the singleton code, global bound and saturated count,
alongside the slice dispatch, source row and runtime.

## Creating private tuples

The `tuplenew` extraction takes `PyTuple_New`, `PyTuple_SetItem` and
the inline type, count and size readers from the same pinned
`Objects/tupleobject.c` unit. It checks the projected layouts and
function types against that unit. For `Py_XSETREF`, RefinedC requires
the two occurrences of `__typeof__(*p)` to be written as `PyObject *`.
The generator checks the destination declaration, the number of
occurrences and equal native object code before accepting that change.

[TupleNew.v](../implementations/cpython/TupleNew.v) proves
`wp_PyTuple_New` for every signed size with separate continuations for
the empty singleton and `tuple_alloc`. A null allocation returns
immediately. A non-null one supplies a positive size, a bounded header
and writable inline cells. [TupleZero.v](../implementations/cpython/TupleZero.v)
verifies the actual initialization loop by advancing a prefix of null
pointers over the old bytes. At the call to `_PyObject_GC_TRACK` every
slot has been written, including on a cache hit. The rule exposes that
call as a separate obligation.

[TupleUnique.v](../implementations/cpython/TupleUnique.v) verifies
the signed eight-byte `Py_REFCNT` read by joining the low count with
the zero upper word and returning both shares. The short-circuit type
and count test admits only tuple-family objects with count one.
[TupleSet.v](../implementations/cpython/TupleSet.v) then proves
`wp_PyTuple_SetItem` at each branch. A failed guard consumes the new
reference and invokes `_PyErr_BadInternalCall` at the checked tuple
source location. A failed signed bounds test consumes it and invokes
`PyErr_SetString` through the index-error global. A successful call
saves the old pointer, installs the new one and invokes `Py_XDECREF`
on the displaced pointer. The release continuation gets the complete
updated array before the call, so it can reason about reentrancy.
These branch rules require the selected reference-release and error
calls, with access to the diagnostic data on failure.

[TupleCreate.v](../implementations/cpython/TupleCreate.v) links all
three size cases to the extracted allocator or singleton reader.
A negative size still needs the line-38 diagnostic service. The empty
case gives a caller root to the already published singleton and
preserves its saturated count. A positive size uses the same cache and
allocation protocol as tuple conversion. Success returns a tracked
[private tuple](../implementations/cpython/TuplePrivate.v) with count
one, no external references, null slots and a fresh identity. Its type
is the static tuple class with a saturated count. The public sequence
graph is unchanged until publication.

The Limited API client `client_tuple_cancel` creates a tuple and
immediately drops the unpublished builder. Its
[portable proof](../examples/construction/Proof.v) uses the
[shared cancellation rule](../theories/Iris/CancelBuild.v).
Success consumes the private reference. If creation raises, the
client returns `-1` with that same exception and the state produced
by creation. No assumption about freelists enters this contract.

[TupleCancelClient.v](../implementations/cpython/TupleCancelClient.v)
proves the same generated client returns zero on a cache hit, under
the immediate-destruction conditions above and with an initial bucket
count of 1–2000. The proof recovers the exact head, next pointer,
bucket count, GC links, recursion budget and reusable block. This
lets the caller run it again with the same resources. The native test
exercises sizes 0–21 twice, a negative size and `sys.maxsize`.
Only the implementation proof assumes a specific cache state.
The [tuple witness client](occupied-tuple.md#from-allocation-to-a-published-tuple)
uses this rollback path after a second, fallible allocation. Reporting
its error can change the neighbors of the tuple before destruction.

[TupleFill.v](../implementations/cpython/TupleFill.v) checks the real
count before each store. A hole receives an owned root and its old
`NULL` passes through the extracted `Py_XDECREF` without invoking a
destructor. Replacement of a filled slot instead hands the old root
and updated tuple to the release continuation. During construction the
private tuple owns one root per occupied slot, even for repeated
references to the same object. [TuplePublish.v](../implementations/cpython/TuplePublish.v)
requires every slot to be filled and the identity to be fresh in the
current graph. It exchanges all the slot roots for graph edges, keeps
the physical multiplicities consistent and issues the new tuple's
root. [TupleCommit.v](../implementations/cpython/TupleCommit.v)
separates this complete private state from publication. Publication
changes the row's phase while preserving the object record and counts. A caller interleaving other operations must preserve
freshness until this step.

[TupleConstructionClients.v](../implementations/cpython/TupleConstructionClients.v)
applies these rules to the generated `client_tuple_new` for positive
sizes and `client_tuple_fill` for any vacant index. Its
`wp_client_tuple_one` verifies the whole singleton-building C function.
Allocation failure returns a null pointer with a pending exception and
the original receiver. Success runs the extracted `Py_NewRef` chain,
fills slot zero and publishes the tuple. The returned row can be used
directly by the size and indexed-read proofs above.

The intermediate result `wp_client_tuple_one_ready` includes the
`complete_build` relation for `storage_construction`.
`wp_client_tuple_one_api` derives the existing generated client's
`one_post` using the same `list_runtime` and counted roots. This proof
covers the singleton client's actual calls and requires no general
promise that an arbitrary index is valid or an arbitrary tuple unique.

[TupleCachedBuilder.v](../implementations/cpython/TupleCachedBuilder.v)
uses a populated bucket to prove the exact successful address for
both the new and singleton clients. [TuplePair.v](../implementations/cpython/TuplePair.v)
constructs a two-slot tuple through separate generated calls. It fills
index 1 before index 0, consumes two caller roots that may point to the
same object and publishes the result. [TupleObserve.v](../implementations/cpython/TupleObserve.v)
runs the size and promotion clients, then the exported `Py_DecRef` on
the returned reference. The tuple's stored edge prevents final release
of the selected item. These readback theorems cover the singleton and
either index of the pair and retain the complete row and tuple root.

## Refused assignments and diagnostics

CPython checks the receiver's count before the signed bounds check.
[TupleShared.v](../implementations/cpython/TupleShared.v) derives the
nonunique count from two caller roots. The count can be saturated, and
neither the tuple length nor an array permission is needed. The
generated `client_tuple_fill` then satisfies `shared_tuple_spec`.
For a private tuple with count one and an invalid index,
[TupleInvalid.v](../implementations/cpython/TupleInvalid.v) returns the
unchanged builder and the `InvalidSlot` case of `fill_post`.

Both proofs run `Py_XDECREF` on the incoming reference **before**
reporting the error. [TupleReject.v](../implementations/cpython/TupleReject.v)
passes the resulting heap to the reporter. A last-reference destructor
can reenter the runtime under the sequence release contract.
[TupleRejectSelf.v](../implementations/cpython/TupleRejectSelf.v)
uses a stronger argument when the value and the published receiver
are the same object. The incoming root itself suffices to defeat the
uniqueness test. The receiver's other root excludes finalization on the
subsequent decrement. The proof recovers the original row and its
contents even if installing the error changes other objects.

[TupleReport.v](../implementations/cpython/TupleReport.v) links the
shared case and negative-size `client_tuple_new` to the extracted
`_PyErr_BadInternalCall`. The remaining formatting contract sees the
actual file and lines 118 and 38 of the pinned `Objects/tupleobject.c`.
The negative-size theorem permits a changed heap after reporting.

For tuple index failures, [TupleDiagnosticApi.v](../implementations/cpython/TupleDiagnosticApi.v)
links the generated getter and invalid assignment clients to the
extracted [string setter](cpython-diagnostics.md). The two paths use
different checked messages. The sequence runtime lends its
`PyExc_IndexError` cell, class handle and C string to the call and
recovers them with the pending indicator. The reserve supplies thread
access. [ListDiagnosticCounts.v](../implementations/cpython/ListDiagnosticCounts.v)
proves that the temporary message can be tested and executes its
`Py_DECREF`. UTF-8 conversion, installation via `_PyErr_SetObject` and
possible last-reference destruction still require services. The model
must admit the concrete class, release and error effects for these sites.

[The self-assignment client](../examples/construction/construction.c)
calls `client_tuple_fill(receiver, index, (Py_NewRef)(receiver))`.
Its [C API proof](../examples/construction/Proof.v) assumes the tuple
is shared. [TupleSelf.v](../implementations/cpython/TupleSelf.v)
removes that assumption using the actual `Py_NewRef` and count check.
One caller root suffices on entry. The client creates the second root,
loses it on rejection and retains the original tuple. This works for
every signed index. The native test exercises an empty and a nonempty
tuple, both endpoints of `Py_ssize_t` and index zero. It checks that
`SystemError` wins over any bounds error and the count is unchanged.

[TupleFormat.v](../implementations/cpython/TupleFormat.v) continues
both file-and-line reports through the [formatted setter](cpython-diagnostics.md#formatting-the-internal-diagnostic).
`wp_tuple_self_rendered` and `wp_tuple_negative_rendered` verify that
a successfully produced message contains `Objects/tupleobject.c`, the
correct source line and the fixed explanation. If rendering fails, the
postcondition propagates that error instead. The self-assignment proof
uses an identity effect for the stolen alias alone. Release of the
temporary message can still run an independent destructor.
