# Reading exception arguments around a release

Both [Limited API clients](../examples/argument_swap/argument_swap.c) call
`PyException_GetArgs` to save the old tuple, then `PyException_SetArgs`
to install a replacement. They return a second strong reference, sampled
at different points relative to `Py_DecRef` of the saved tuple.

Suppose the old tuple holds an object whose finalizer sets
`owner.args = owner.spare`. The caller passes a distinct replacement tuple.
The native cases observe the following results.

| Old tuple retained elsewhere | Operation order after the setter | Returned tuple | Field at client return |
| --- | --- | --- | --- |
| No | Get, drop | Replacement | Spare |
| No | Drop, get | Spare | Spare |
| Yes | Either | Replacement | Replacement |

The third case delays the finalizer. Dropping that extra reference changes
the field to the spare while the caller still owns the replacement.
A repeated element in the old tuple runs the finalizer only once.
The [native test](../examples/argument_swap/check_argument_swap.py) checks
all these cases, including reference counts before and after the caller
releases the result. A self-assignment case removes the field and the
caller's input, then checks that the answer alone keeps its element alive.

## Contracts

The [pure relation](../theories/Runtime/ArgumentSwap.v) names the state
immediately after the setter and the state after the explicit release.
The getter samples the chosen state. A caller can derive that the late
result agrees with the final field unconditionally. For the early result
to agree with the value passed to the setter, the caller needs evidence
about the setter's return state. The shared field relation permits reentry
while the setter releases its old edge. Holding a strong reference to
that old tuple can justify a sharper account of that release.

The [Iris rule](../theories/Iris/ArgumentSwap.v) tracks both inputs on loan,
saves the getter's strong reference across the setter, and consumes it
exactly once. It returns a separate owned answer and preserves the pending
indicator. The premise `readable` requires the exception to be recognized
at the actual second getter. An early read needs no premise about the
termination of a subsequent callback.

The [Caesium proof](../examples/argument_swap/Proof.v) handles both
generated bodies with the same rules for [local pointer
storage](../theories/CAPI/PointerLocal.v). The local bytes alone carry
no right to use a Python object. `wp_body` separates the C statement
proof from the four API calls. `wp_swap` supplies those calls using
the public [field](exception-fields.md) and release contracts. The
underlying getter, setter and release procedures are assumptions of
this theorem.

## Counted realization

[The release scan](../theories/Runtime/QuietPrefix.v) checks detached
items in cleanup order. For each occurrence it counts the remaining
suffix, the pending indicator root and the independent roots, and tests
for incoming graph edges. A duplicate in the suffix protects the current
item. The last occurrence still requires independent protection to make
the entire prefix safe for ordinary decrements. The [Iris
rule](../theories/Iris/QuietPrefix.v) hands a last reference and all
unprocessed items to the callback protocol. It makes no forecast about
those remaining items once a callback can change the graph.

In [the checked run](../theories/Runtime/ArgumentOrder.v) the two call
orders have the same final field and the same finalizer history.
`observation_exact` proves that the read order still uniquely determines
the returned object. The [Iris realization](../theories/Iris/ArgumentOrder.v)
starts from a closed object graph and uses the [four call
rules](../theories/Iris/ArgumentProtocol.v). At the explicit drop,
the early client has **two** independent roots for the replacement,
one for the caller and one for the result. The late client has one.
The old tuple hands off one or two occurrences of the same payload.
Only the last one invokes the [reentrant
setter](../theories/Iris/ArgsFinalizer.v), which loads the owner's
spare argument tuple and installs it. The final ownership multiset
contains exactly the starting roots and one result. Returning that
root permits a sweep that retires the payload.

[The counted client](../examples/argument_swap/Counted.v) uses the same
[service obligations](../theories/Iris/ArgumentServices.v) with C pointers
and separate implementation storage. The ordinary counted getter suffices.
The setter must establish that releasing the held old tuple's field edge
preserves the installed value. The last decrement must discharge the
specified cleanup with the appropriate live roots. The abstract run
realizes those steps by Iris updates. The Caesium result is conditional
on the corresponding physical service proofs.

## Immediate disposal

A physical count table can require removal of the payload by the time
the explicit decrement returns. [The immediate
variant](../theories/Runtime/ArgumentDisposal.v) tests for incoming edges,
ordinary roots and the pending indicator **after** the callback. Publishing
the payload during the callback would block this rule. Here the check
succeeds for both orders, so [the counted retirement
rule](../theories/Iris/RegisteredRetire.v) deletes its live record.
The [new realization](../theories/Iris/ArgumentDisposal.v) proves that
the late getter works on that smaller graph. Giving back the answer
restores the caller multiset without an intervening sweep.

The [corresponding C theorem](../examples/argument_swap/Disposed.v)
uses the same setter and getter obligations. The drop service now returns
both retirement facts. An implementation using ordinary mortal counts
can supply this service after the last release. The theorem does not
force an immortal object or a resurrected one down that path.

## The caller already owns the old tuple

[The retained case](../theories/Runtime/RetainedSwap.v) tracks all the
occurrences in the two schedules, including aliases. A saved getter root
protects the displaced field edge during the setter. The explicit
`Py_DecRef` comes later and needs its own justification. The
[guarded release](../theories/Iris/GuardedRelease.v) checks the graph
and root multiset at that call, including the pending indicator.
[The slot proof](../theories/Iris/RetainedSlot.v) uses this binding
inside the borrowed setter and again in the C client's explicit drop.
The [corresponding C proof](../examples/argument_swap/Retained.v)
applies to any exception field model satisfying the stated quiet
release premises. For `wp_same`, the field edge to the same tuple
itself supplies the proof that the decrement cannot be final.

[The example](../theories/Runtime/ArgumentRetention.v) records only
changes of field value in its history. The getter and the setter still
exchange separate occurrences on self-assignment. At client return
the multiset contains exactly one more occurrence of the input, with
no callback yet. The [checked continuation](../theories/Iris/ArgumentRetention.v)
and native tests distinguish two ways to trigger the callback.

* With a distinct replacement, the caller drops its independent reference
  to the old tuple while keeping the result.
* With self-assignment, the caller releases its original input and
  installs a distinct tuple. The result alone keeps the old tuple
  alive. Releasing it runs the callback.

In both cases the finalizer sees the distinct replacement, installs
the spare and returns. After the caller gives back all temporaries and
the result, the original root multiset is restored. The old tuple and
the payload have both been retired.

## Resurrection and the finalized bit

The [resurrection fixture](../examples/argument_swap/check_argument_swap.py)
has a finalizer that installs the spare tuple, then stores itself in
`owner.__context__`. The remaining payload-to-owner edge closes a cycle.
[The graph](../theories/Runtime/ArgumentRescue.v) records the context
between two edges to the same spare tuple. The [interior edge
rules](../theories/Iris/RegisteredEdge.v) move only the selected occurrence.

Two CPython 3.13.15 entry paths expose different values to this same
finalizer. The fixture observes `gc.is_finalized(self)` inside
`__del__` and checks the resurrected instance again after return.

| Entry path | Inside the method | After resurrection |
| --- | --- | --- |
| Final decrement | False | True |
| Cyclic collection | True | True |

In `Objects/object.c`, `PyObject_CallFinalizerFromDealloc` supplies
temporary protection. `PyObject_CallFinalizer` sets the flag after
`tp_finalize` returns. In `Python/gc.c`, `finalize_garbage` sets the
flag before the call. A deliberate self-edge selects the latter path
in the test, with automatic GC suspended until an explicit collection.

[The direct rules](../theories/Runtime/DirectFinalization.v) keep the
flag clear during the method. A temporary root blocks another direct
last release. [The Iris proof](../theories/Iris/DirectFinalization.v)
uses the same registry as the cyclic rules and marks the object only
on return. These observations concern a GC-capable object with a
finalizer. The two paths also change when the client sees the spare.
With a self-edge, both calls return the replacement before the first
explicit collection.

### A cycle created by a direct callback

[The rescue proof](../theories/Iris/ArgumentRescue.v) uses a single
finalizer registry. It takes a temporary root on entry, runs the nested
argument getter and setter, then publishes an independent occurrence
of the payload into the exception's context. On return, it marks the
payload finalized and relinquishes the temporary protection. The
additional context edge blocks the immediate retirement rule.

[Both call orders](../theories/Iris/RescueClient.v) recover a strong
result. The late getter reads the updated graph. [The continuation
proof](../theories/Iris/ArgumentCycle.v) checks two outcomes after
returning that result. As long as the caller still holds the exception,
collection preserves the payload. Clearing the context then retires
the payload and preserves both references to the spare tuple.
Alternatively, dropping the exception leaves an unreachable pair.
Exactly those two records are swept. In either case the persistent
finalization mark prevents a second invocation within the registry.

### A cycle present before the first callback

In the [self-cycle profile](../theories/Runtime/CyclicArguments.v),
the old tuple holds one or two occurrences of a payload that also
points to itself. The tuple dies during the [client
call](../theories/Iris/CyclicArguments.v). Its reverse release queue
has no last payload reference. Both getter orders return a new
reference to the replacement tuple, independently of the caller's
original reference. The registry still records an uncalled method.

[The collection proof](../theories/Iris/CyclicRescue.v) releases the
returned reference and starts a pass with the payload unreachable.
The collector sets the finalized flag, supplies temporary protection,
and invokes the same nested getter and setter as the direct proof.
The method publishes a context edge before it releases the temporary.
Tracing again preserves the newly reachable payload. Clearing the
context leaves a self-reference. A second pass retires that one
record without invoking the method again.

[The registered collector rules](../theories/Iris/RegisteredFinalizer.v)
include any pending exception in the roots traced by the collector and
preserve its separate ownership. The example uses a clear indicator.
Its collection counts refer only to the records of this graph.
The Python test checks observable field identities and callback
history independently of unrelated garbage. The logical method and
collection services model the selected steps. No CPython collector
implementation proof is assumed.
