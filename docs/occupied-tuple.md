# Reading a private tuple during replacement

A tuple builder can replace an initialized slot while it still owns the
only reference to the tuple. The tuple may hold the last reference to the
old element. When can a destructor
read the new element?

The target is CPython 3.13.15 with the GIL. In `Objects/tupleobject.c`,
`PyTuple_SetItem` first checks the tuple family, reference count and
index. On success `Py_XSETREF` evaluates the old slot, writes the new
pointer and only then calls `Py_XDECREF` on the previous pointer. The
destructor can run synchronously inside that final call. A private tuple
with one complete row is enough for a direct `PyTuple_GetItem` read.

## What is guaranteed

* `Runtime/OccupiedTuple.v` derives the intermediate world from the
  existing `Construction.fill` transition. `displacement` identifies both
  the visible replacement and the world passed to `on_item_release`.
  Release may still change the world before the setter returns.
* `Iris/OccupiedTuple.v` exchanges the caller's new root for the old edge
  of the tuple. `retain_observed` describes a possible observer which
  retains the replacement, then consumes the old root. It accounts for
  every occurrence even if two references have the same identity.
* `CPython/TupleDisplace.v` proves the occupied success path with the
  generated CPython setter, including `Py_XDECREF` and `Py_DECREF`.
  The C builder initially keeps one root per initialized slot. After the
  write the proof installs the updated row in the graph, moves the new
  contents from roots to edges and gives the old root to the decrement.
  The tuple remains private and fully initialized.
* `CPython/DropContinuation.v` separates the zero-count object and the
  other objects' counts. On this branch `TupleReentry.ready_while_dying`
  excludes the dying object from every installed tuple slot. The proof of
  `wp_reentrant_get` uses the CPython getter with the same tuple row and
  restores it. The borrowed read does not increment the replacement.
* `CPython/TupleReentryClients.v` connects these steps to the generated
  `client_tuple_fill` wrapper. In particular `wp_client_retained` proves
  that the old object cannot be deallocated if another occurrence
  survives. `wp_client_same_value` applies this even to a one-slot tuple.

The generic setter proof distinguishes an actual zero-count callback
from a decrement that returns directly. It accepts the implementation
of the last-reference action as a linear continuation, and does not
require that action on the retained path. This matters for a destructor
which needs a writable cell exactly once. Having a slot as the only
visible reference alone does not rule out an immortal physical count.

## When the destructor must run

[`last_reference`](../implementations/cpython/LastReference.v) records
a physical count of one and an authoritative graph with one root for
the element and no incoming edges or external references. The element
may already be in the builder. Each initialized slot still owns its
root until the tuple row is installed.

[`prepare_private_last`](../implementations/cpython/TupleLast.v) transfers
the new slot contents into graph edges, keeping the old root and its
count separate. The old root has already been returned to the setter.
If the element also appeared in the new row, that slot would require a
second root. The uniqueness proof rules this out. The transfer preserves
the other counts and cannot introduce an edge to the old object.

`wp_client_displace_last` uses the count of one to force the decrement
through zero. The callback supplies the exact postcondition and final
world. Together with `wp_client_retained`, this separates three cases.

| Evidence available to the setter | Possible result of the decrement |
| --- | --- |
| The old object still appears in a slot | It survives |
| One remaining root, no other references, exact physical count of one | The deallocator runs |
| Only the private builder and ordinary counted runtime | Either path |

## An observer in the C API

`examples/construction/construction.c` contains the translated
`client_tuple_observer` capsule destructor. Its payload borrows the
containing tuple, and its context points to a caller-owned output cell.
The destructor reads slot zero and stores that exact borrowed pointer in
the cell. `Observer.wp_observer` proves the code using the language-neutral
capsule contracts at the C binding. `CPython/TupleObserver.wp_observe`
links the same code to the CPython tuple getter during the zero-count
continuation. It takes the capsule address lookups as subcalls.

[`wp_client_tuple_observation`](../implementations/cpython/CapsuleClients.v)
specializes the last-reference theorem to that observer. Starting with
the initialized builder, a new root for the replacement and an armed
capsule in slot zero, the client returns zero. The postcondition contains
the completed tuple, the exact pointer in the output cell, the retired
capsule identity and the counted runtime after retirement. The proof
uses the following CPython paths.

1. `_Py_Dealloc` reads the type and its `tp_dealloc` slot with the
   reference tracer disabled. `capsule_dealloc` calls
   `PyObject_GC_UnTrack` before loading the destructor. An ordinary
   newly created capsule has clear links. The proof also covers a
   linked capsule and restores the neighboring links on that path.
2. The generated destructor calls `PyCapsule_GetContext` and
   `PyCapsule_GetPointer`. The exact type and non-null payload satisfy
   both validators. The two null names compare equal without a string
   read. The destructor reads the installed tuple via `PyTuple_GetItem`
   and stores its borrowed result in the context cell.
3. [Leaf retirement](../implementations/cpython/LeafRetirement.v)
   removes the capsule from the graph. The model treats the raw addresses
   as borrows. The only strong edge is to the saturated capsule class.
   No other physical count changes. The capsule has no sequence row and
   is outside the protected resident set.
4. [Storage reclamation](../implementations/cpython/CapsuleStorage.v)
   combines the zero count, type, four accessed fields and two untouched
   fields with the GC prefix. `PyObject_GC_Del` updates the generation
   counter and hands the exact block to the object-domain free contract.

The theorem requires the release policy to permit that retirement.
It assumes the loaded function entries and the allocator contract.
The generated decrement uses the checked sign-bit projection of the
immortality test described in the [reference-count guide](reference-counts.md).

## Setting up the observer

The translated [`client_observed_fill`](../examples/construction/construction.c)
takes a private tuple with one empty slot, a borrowed replacement and a
writable output cell. It creates an unnamed capsule with the tuple as
payload. It writes the context **before** moving the capsule into slot
zero. Only then does it install the destructor, using the borrow from
the private slot. It promotes the replacement with `Py_NewRef` and
overwrites the slot.

[`wp_observed_fill`](../examples/construction/Proof.v) proves the generated
control flow from the [successive calls](../examples/construction/Setup.v).
Allocation failure returns `-1` before either tuple write. A successful
constructor must give the caller enough resources to prove the three
intermediate status checks return zero. The
[CPython setter rules](../implementations/cpython/CapsuleInstall.v)
preserve the capsule fields across the first fill.

The generated `client_tuple_witness` supplies the builder by calling
`client_tuple_new(1)`. Its [control-flow rule](../examples/construction/Proof.v)
returns a null result directly if tuple creation fails. If the fill fails,
it calls `Py_DecRef` on the private tuple before returning null. A successful
fill returns the tuple itself. The rule takes a proof of cleanup in the
state returned by the failed fill.

The native tests call this C client directly and compare it with a version
in [`inspect.c`](../examples/construction/inspect.c) that also checks
`PyObject_GC_IsTracked`. Both keep the tuple alive while the test reads
the result. The tests check identity
and the precise reference-count delta for an object, a list and a
dictionary. For the immortal values `None`, `True` and `42`, they check
identity without assuming that retaining a reference changes a count.

The observer borrows the payload and context only for the enclosing
call. This argument does not authorize mutation after publication.

## Linking setup to reclamation

[`wp_client_observed_fill`](../implementations/cpython/CapsuleLinked.v)
links that C control flow to the translated CPython bodies. The
[runtime relation](../theories/Runtime/TupleObservation.v) records both
fills and the precise world of the borrowed read. The release policy
may change the final world. This instance requires it to allow retirement
of the temporary capsule.

* On success, the return code is zero. The caller recovers the initialized
  private tuple and its root. Slot zero owns the promoted replacement.
  The output cell holds the same address as a borrow. The temporary
  capsule has a permanent retirement record, and its 80-byte allocation
  has been returned to the object allocator.
* If allocation fails, the return code is `-1`. The caller recovers
  the tuple with its hole, the writable cell and the unchanged sequence
  world. The [reserve](cpython-recovery.md) identifies the pending
  `MemoryError`. Neither tuple store occurs.

Allocation and reclamation use one fixed allocator table. Its aligned
allocation and free callbacks are assumptions. The proof also requires
the loaded function entries, the class and GC layout facts, a supply of
identities for non-null addresses, and space for the temporary increment
of the allocation counter. Exclusive ownership of the new low count
word rules out aliases with live objects and the private tuple. The
[GC accounting rule](../implementations/cpython/TransientGC.v) restores
the count while retaining any collection request made on allocation.

## From allocation to a published tuple

The [fallible construction rule](../theories/Iris/FallibleBuild.v)
separates three calls. The first creates a private builder. The second
either finishes it or returns the vacant builder, the caller's inputs
and an exception. The third consumes that builder in the world left by
the failed call. It must preserve the pending exception. An error from
creation itself skips both later calls. The
[success and failure characterizations](../theories/Runtime/FallibleBuild.v)
identify which operation produced the result and which state is
visible to the caller.

[`wp_tuple_witness_api`](../examples/construction/Proof.v) applies the
rule to the generated C wrapper. Its premises include a contract for
one use of the observed fill. An ordinary tuple setter alone cannot
guarantee synchronous invocation of a destructor. In particular a
runtime that defers finalization would need a separate lifetime
argument before the observer could borrow this output cell.
The [C binding](../theories/CAPI/FallibleBuild.v) tests the decoded
integer status. If the constructor returned a null pointer, the
wrapper returns its original representation. If cleanup ran, the
wrapper returns an explicit `NULL`.

[`wp_client_tuple_witness`](../implementations/cpython/TupleWitness.v)
proves the whole wrapper for CPython when the one-slot tuple cache
starts with 1–2000 entries. It needs the layout, allocator and release
conditions above, a fresh identity for the head block, the same
interpreter and runtime on both paths, and enough recursion budget
for [immediate tuple destruction](cpython-tuple.md).

| Capsule allocation | Caller receives | Cache and GC state |
| --- | --- | --- |
| Succeeds | A new owned reference to the published one-item tuple. The cell contains the exact borrowed item pointer. | One fewer cached tuple. The tuple remains tracked. The temporary capsule has been retired and freed. |
| Fails | A null pointer, the writable cell and the selected pending `MemoryError`. | The original count, head, next pointer and reusable block. Only [exception recovery](cpython-recovery.md#removing-a-private-tuple-after-reporting-an-error) changes the generation. |

The [refinement proof](../implementations/cpython/TupleWitnessRefinement.v)
packages these resources as the portable result. It uses the
[sequence model](../theories/Runtime/TupleWitness.v) with a borrowed
observer, and requires its error policy to admit the selected
exception while the tuple still has one hole. The stronger physical
theorem keeps the exact cache, allocation controls and retirement
record available.

## Starting with an empty cache

[`wp_tuple_miss`](../implementations/cpython/TupleMiss.v) covers
`PyTuple_New(n)` for every cacheable length from 1 through 20 when
the corresponding bucket is empty. The null head read leaves both
bucket cells intact. The [storage proof](../implementations/cpython/TupleMissStorage.v)
follows the variable-size allocator. It requests two GC links, a
three-word header and exactly one word per slot. The first inline
slot already belongs to the C struct. For one item the entire
allocation is 48 bytes. Allocation failure leaves the accounting
unchanged. On success the zeroing loop runs before GC insertion.

[`wp_client_tuple_witness_cold`](../implementations/cpython/TupleWitnessCold.v)
uses this result for the one-item client. Both allocation sites
share the allocator table, GC controls, thread and exception reserve.
The initial counter must have room for two increments. A fresh tuple
identity is obtained from the allocated address and exclusive count
word. The release policy must cover the actual identity selected.

| First failure | Output | State after return |
| --- | --- | --- |
| Tuple allocation | Null with the selected error pending | Empty cache and original allocation counter |
| Capsule allocation | Null with the selected error pending | One cached tuple, its allocation ticket and one additional allocation |
| Neither allocation fails | Owned tuple and the borrowed item pointer in the output cell | Empty cache, tracked tuple and its ticket, temporary capsule retired and freed |

The second and third cases use the same observer and cleanup proof
as a cache hit. In particular, an exception inserted after the
tuple stays tracked when the tuple is removed. The
[portable postcondition](../implementations/cpython/TupleColdRefinement.v)
is identical for both starting cache states. On a miss the abstract
error policy must admit the selected exception both before creation
and while the tuple still has an empty slot.

## What the individual API contracts establish

[`wp_witness_from_apis`](../examples/construction/ObservedApi.v)
opens the call to `client_observed_fill` inside the portable proof.
It uses the capsule constructor and setters, the retaining operation,
the tuple constructor, two calls to the same stealing setter and
publication. The [Iris proof](../theories/Iris/ObservedFill.v)
uses the constructor's owned capsule for the context edit. After
the first stealing write, the private slot lends the capsule back
for the destructor edit. The second write consumes a new reference
to the caller's value.

The [additional permissions](../theories/Iris/ObserverAccess.v)
identify the capsule before and after that ownership transfer. Arming
it transfers the writable cell and supplies a linear guarantee about
the subsequent release. Recovering the cell with the observed value
requires the successful write, the armed observer and the runtime
state on exit. [`release_order`](../theories/Runtime/ObservedFill.v)
identifies the world in which slot zero already contains the new
value, followed by invocation and retirement. This is a conditional
client proof. The CPython implementation proof above independently
steps through the destructor and its getters.

## Saving the first exception and trying again

The Limited API client [`client_tuple_retry`](../examples/construction/construction.c)
starts with a separate null output slot for an exception. It calls
`client_tuple_witness` and returns immediately on success. On failure
it transfers the pending exception into that slot with
`PyErr_GetRaisedException` and tries once more.

| First call | Retry | Exception slot | Pending exception |
| --- | --- | --- | --- |
| Returns a tuple | Skipped | Null | None |
| Raises `e` | Returns a tuple | Owned reference to `e` | None |
| Raises `e` | Raises `f` | Owned reference to `e` | `f` |

The two errors can be the same object. In that case there are still
two ownership obligations. A caller must eventually consume the
reference it takes from the output slot.

The [runtime relation](../theories/Runtime/SavedRetry.v) retains the
first error's identity and starts the second call in the state left
by the failure. Taking the error requires no release callback.
Forgetting the identity gives the existing retry-once relation with
an identity transition between attempts. The [Iris rule](../theories/Iris/SavedRetry.v)
requires just one proof of the second invocation for the states
reachable by failure. The [client proof](../examples/construction/Proof.v)
uses the [C binding](../theories/CAPI/SavedRetry.v) to check the branch
and store in the [generated wrapper](../examples/construction/Retry.v).

The CPython proofs follow both attempts and the
[exception getter](../implementations/cpython/ReserveTake.v). If the
first call [popped a tuple](../implementations/cpython/TupleRetry.v),
the retry uses that exact address. If the call
[started with an empty cache](../implementations/cpython/TupleRetryCold.v),
only failure of tuple allocation can require another tuple allocation.
An error inserted into the GC list remains tracked while the retry
runs. A second failure selects the next free error, falling back to
the singleton if the reserve is now empty. The
[two refinement theorems](../implementations/cpython/TupleRetryRefinement.v)
return the same portable postcondition. They require the error policy
to allow both selections. They permit a second failure.

[`wp_retry_from_apis_at`](../examples/construction/ObservedApi.v)
opens both witness calls using the individual API contracts. The
constructor, getter, setters and cleanup code are shared. The first
observer permission is linear. A second permission is needed only
for a world the first failure can reach. The input loan is returned
after either outcome.

## Reading the outputs

The [output cell](../theories/CAPI/OutputBytes.v) can carry an optional
snapshot. Supply `Some old` to the `_at` rules to keep every byte of
`old` on failure. No pointer decoding is needed. Supplying `None`
recovers the original writable-storage rules. Success in either case
returns the pointer observed during the destructor call.

[`saved_output_failed`](../theories/CAPI/SavedRetry.v) uses a null return
to recover both failing transitions, the first exception in its output
slot, the current exception in the runtime, and the input resources.
`saved_output_succeeded` recovers the owned tuple, a clear error
indicator and the observed input. The exception slot is still null if
the first call succeeded.

The [concrete failure rules](../implementations/cpython/TupleRetryFailure.v)
keep the original bytes, the exact [saved reference](../implementations/cpython/ReserveOutput.v)
and the second pending reference together with the allocation state.
A cache hit restores the same slot. After starting from an empty
bucket, the bucket either stays empty or contains the tuple acquired
during one of the two attempts, with its allocation ticket.

The [inspection proof](../implementations/cpython/ReserveIndicator.v)
borrows the second instance's type field, reads `MemoryError` and
restores that field. [`client_restore_and_check`](../examples/integer/integer.c)
can take and reinstall the pending reference before the read.
`wp_check_retry_failure` keeps the first instance in the output slot
throughout. `wp_take_retry_failure` then transfers the second reference
to the caller and clears the indicator. With an empty reserve, the two
references have the same address.

## Testing both allocation failures

The CPython-only [probe](../examples/construction/probe.c) runs in
a separate process with full headers. It temporarily wraps the object
allocator during each call and restores it before inspecting the
result. A full collection clears the tuple cache. The probe either
leaves it empty or puts a known one-slot tuple at its head.

It refuses the 48-byte tuple request on a miss, or the 80-byte capsule
request on a miss or hit. The test holds all 16 reserved errors and
then returns zero, one or two in a known order. This gives the
expected addresses of both exceptions, including the singleton when
the reserve runs out. The probe checks the error type before and
after taking and reinstalling the pending exception. It also checks
the observer cell byte for byte, using both Python `None` and an
arbitrary byte pattern as the initial contents.

The probe runs 30 schedules. Nine retry in the test harness and nine
exercise a successful retry inside the Limited API wrapper. The other
twelve reject both attempts. After a capsule failure, a later success
must use the same tuple address without a tuple allocation. It must
return the right element and borrowed pointer. Dropping the tuple
must restore the input reference count.
