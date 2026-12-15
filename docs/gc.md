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
