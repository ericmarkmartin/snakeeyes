# Cyclic finalization and resurrection

[Runtime/Finalizers.v](../theories/Runtime/Finalizers.v) provides a
one-shot finalization policy over the [object graph](iris.md).
The object table, multiset of logical roots and finalizer registry
can change during a callback.

The order follows the [cyclic collector in CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Python/gc.c#L961-L997).
It records the invocation before dispatch, keeps a temporary strong
reference to the receiver while calling its finalizer and releases
that temporary protection afterwards. The separate
[deallocation path](https://github.com/python/cpython/blob/v3.13.15/Objects/object.c#L556-L603)
can set the finalized flag after calling the method. The policy here
is scoped to cyclic finalization.

## Reentrant calls

[Iris/Finalizers.v](../theories/Iris/Finalizers.v) gives each armed
object a writable registry entry. Beginning the call turns it into
a permanent mark. A snapshot of previous marks proves that later
callbacks cannot forget them, even during nested cleanup.
`pass_once` proves that the dispatch list contains no duplicate
identity. A resurrected object keeps the mark.

[FinalizerCalls](../theories/Iris/FinalizerCalls.v) first saves the
incoming exception indicator while its root stays protected. The
method runs with a clear indicator. A raised exception goes through
the supplied unraisable reporter, which consumes its exception root.
The binding restores the old indicator and the driver releases its
temporary receiver root. The callback may have kept another root or
added new strong edges.

## Fresh trace and retirement

[CPython checks for resurrection](https://github.com/python/cpython/blob/v3.13.15/Python/gc.c#L1411-L1434)
after finalization. Here the driver recomputes
[reachability](tracing.md) in the returned world. It can only sweep
when every still-armed object is reachable. Additional unreachable
objects with outstanding callbacks require another processing step.
The `traced_cycle` specialization of the [GC model](gc.md) counts the
records retired by this final sweep. It assumes the automatic
collection setting stays unchanged and there are no uncollectable
objects. The policy leaves finalizer selection, weak-reference
processing order and physical destruction to the implementation.

## A cycle survives one collection

[GraphBootstrap](../theories/Iris/GraphBootstrap.v) imports a closed
heap under fresh ghost names. It supplies a separate token for each
root, including repeated identities, and preserves evidence for
previously retired entries.

The [resurrection example](../theories/Iris/ResurrectionCycle.v) uses
that rule to construct two objects pointing at each other and a
separate rooted object representing the saved exception.
[Its abstract callback](../theories/Iris/Resurrection.v) keeps one
reference to its receiver and raises an error represented by the
same identity. The reporter consumes the independent error root.
The original exception is restored.

| Collection | What the example proves |
| --- | --- |
| First | Both nodes survive. The finalized bit is set and the count is zero. |
| After releasing the retained root | Both nodes retire, the count is two and the finalizer cannot run again. |

These are Iris proofs over abstract bindings. Representing native
object layouts and verifying the machine code for a specific
collector require separate arguments.
