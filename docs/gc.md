# Cyclic collection

[Runtime/GC.v](../theories/Runtime/GC.v) separates two controls. A
program can disable collection, and a callback can be running inside
an active collection. `PyGC_Collect` returns zero without invoking a
callback in either case. This differs from Python's `gc.collect()`,
which can request a collection while automatic collection is disabled.

An enabled idle collector invokes the runtime's cycle relation with
the reentrancy guard set. The result counts collected and uncollectable
objects. A zero count alone says nothing about callback side effects.
The return clears the guard and preserves the setting left by callbacks.
The runtime is responsible for weak references, resurrection, finalizers
and reporting unraisable errors in that relation.

[Iris/GC.v](../theories/Iris/GC.v) preserves the incoming exception
indicator. `collect_with_saved_indicator` shows how to keep its root
while the cycle sees a clear indicator. `sweep_group` instantiates a
simpler cycle that retires an isolated group of live records with no
incoming edges from survivors or roots. This case uses the same
[object graph](iris.md) and tombstones as other retirement operations.
The group proof requires full member facts. It does not model the
algorithm that CPython uses to find those records.

## Object operations

The observation contracts allow a type's `tp_is_gc` hook to run before
the flags are read. A known pure hook and known header bits yield an
exact answer via `wp_observe_known`. Nonparticipants return false for
both tracking and finalization. A resurrected object can be finalized
and still live.

The [C bindings](../theories/CAPI/GC.v) require a private permission to
change tracking, including valid traversal fields for `PyObject_GC_Track`.
Double tracking is outside the contract. Untracking twice is safe.
Relinking preserves the finalization bit. `PyObject_GC_Del` consumes a
separate permission for a drained, untracked allocation. Releasing the
type's own reference remains the caller's responsibility.

## Clients and tests

[The pause client](../examples/gc/Proof.v) disables collection, calls
`PyGC_Collect`, conditionally re-enables collection and reads the switch.
Its postcondition recovers the entire input state and pending exception.
[Native tests](../examples/gc/check_gc.py) use a heap type with a custom
deallocator for the storage operations, a resurrecting Python object,
and real collection callbacks. They exercise the guard, a change to the
enabled flag during collection and an unraisable callback error with a
saved exception.

## Reading a flag during finalization

The [read model](../theories/Runtime/FinalizerRead.v) specializes the
query to a participating object that stays tracked and has no dynamic
inquiry. The [Iris observer](../theories/Iris/FinalizerRead.v) borrows
the graph, registry and caller root. It is realizable and satisfies
the shared observation contract. A positive `IsFinalized` result
yields a persistent mark for this identity in this registry. It
excludes another call even after reentry changes the graph. Reading
again still requires a live reference. A negative result only describes
the world of the read.

The [generated C client](../examples/gc/FinalizerRead.v) preserves
this distinction. The [implementation proof](../implementations/cpython/GCFinalizerRead.v)
opens the actual inquiry and link permissions for CPython's two
observation functions. The [callback proof](../implementations/cpython/GCFinalizerView.v)
borrows the existing `tp_finalize` view and a separate null
`tp_is_gc` slot. No second copy of the object's type field, type
flags or masked previous link is required.

[The cyclic entry proof](../implementations/cpython/GCFinalizerStart.v)
composes the private CPython bit test, mark, `Py_INCREF` and the
generated finalized query. It establishes that the gate read zero,
the graph gained one callback root and the client read one. Counts
include every incoming edge and the ordinary roots. The composition
assumes the driver has selected the object and supplies those calls
in order. It does not verify `finalize_garbage` or callback dispatch.
The native check reads both flags inside a resurrecting exception's
`__del__`, after return and after another collection. Direct entry
observes an unset flag. A self-edge delays entry to cyclic collection,
where the flag is already set. See the [argument replacement
example](argument-swap.md) for the observable effect on field reads.

## When a completed collection has an exact result

[A completed pass](../theories/Runtime/CollectorPass.v) makes it
possible to prove an exact count from the public collection relation.
Every allowed pass that reaches a state ready to sweep must agree on
the graph and roots at that point. The count follows from tracing
those roots. The [exception fixture](../theories/Runtime/RescuePass.v)
proves this agreement even though collection can call user code.

| Before an enabled idle call | Required action | Reclaimed in this graph | After |
| --- | --- | --- | --- |
| Unreachable payload with a self-edge | Run the rescue method | 0 | Held as context |
| Held as context | Keep the reachable payload | 0 | Held as context |
| Context cleared, self-edge left | Sweep without another callback | 1 | Retired |
| Already retired | Preserve the survivors | 0 | Retired |

Only the first row requires a method. Its unmarked payload is
unreachable, so the empty pass fails the readiness check. The method
installs the context edge. By the time reachability is checked again,
the payload is reachable and no record can be collected. The counts
exclude all objects outside this model.

The [Iris binding](../theories/Iris/CollectorPass.v) frames the
indicator and control resources across an indexed update. Its
[realization](../theories/Iris/RescuePass.v) covers all four rows and
the idle cases. In [the pending-owner
proof](../theories/Iris/RescueTrace.v) the indicator owns the single
caller reference to the owner. Taking it temporarily permits the
context clear, after which the original reference returns to the
indicator for the second collection.

[The C proof](../examples/gc/CollectExact.v) gives this result to the
generated collection client. The [CPython
specialization](../implementations/cpython/GCRescuePass.v) executes
the public driver guard and exception save and restore. It requires
a contract for the internal collection routine, including dispatch
and return of the modeled callback and the physical assets for the
next graph.

## Clearing a saved exception between collections

[`client_collect_clear_pending`](../examples/gc/gc.c) first calls
`PyGC_Collect` and takes the current exception with
`PyErr_GetRaisedException`. An empty indicator makes it return `-1`
with no error set. The first collection's effects remain visible.
The `-1` result is the client's own convention for a missing receiver.

The two-pass theorem requires a live exception instance in the incoming
indicator. It must be the owner of the context field in the graph.
Its strong reference belongs to the indicator on entry. Taking the
exception moves that reference to the client and clears the indicator.
The client passes the live receiver to `PyException_SetContext` with
a null replacement, restores the saved pointer with
`PyErr_SetRaisedException`, then returns the second collection's count.
Restoring transfers ownership back to the indicator.

The [pointer rule](../theories/CAPI/PendingAction.v) lets a callee
borrow the receiver and change the world. It requires permission to
test the pointer and a clear outgoing indicator. A callee that leaves
another exception pending needs the full replacement protocol, since
restoring can then drop the displaced error and run more user code.
The [client proof](../examples/gc/PendingApi.v) uses this rule with
the enabled, idle collector and the rescue graph above.

[The linked proof](../implementations/cpython/GCPendingClear.v)
shares the [thread and indicator helpers](../implementations/cpython/GCPendingThread.v)
with the public collection wrapper. In the [context store](../implementations/cpython/GCPendingEdge.v)
the old context becomes a temporary root after the field changes.
Its exact mortal count is two, from the temporary and a self-edge.
The verified decrement leaves one, so this drop cannot call a
deallocator. In the second pass the payload is unreachable and
already finalized. The modeled collector retires it and the incoming
exception remains pending. The physical proof exposes the context
cell and the payload's count word. It assumes a service for
`gc_collect_main`, including the callback schedule, the rescue
method's effects and the physical changes made by sweeping.

The [native check](../examples/gc/check_gc.py) exercises both paths.
It creates a weak reference *after* the payload is rescued and checks
that it expires after the second pass. Without a pending owner it
checks that the client stopped after one collection, then performs
the clear and second collection itself. With a pending owner the
[test adapter](../examples/gc/inspect.c) checks that the exact same
exception instance is restored. The native count can include other
unreachable objects, so only the modeled graph has an exact count
of one.
