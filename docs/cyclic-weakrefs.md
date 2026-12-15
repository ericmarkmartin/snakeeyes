# Weak references during cyclic finalization

A target can be live when its weak references are disconnected.
If a [finalizer](finalizers.md) resurrects the target, those old
references stay dead. A newly created reference to the same identity
can still be live.

[Runtime/CyclicWeakrefs.v](../theories/Runtime/CyclicWeakrefs.v)
extends the [weak object graph](weak-storage.md) with a set of
disconnected weak-reference identities. The set only grows. The
historical link still identifies the original target, and the weak
reference keeps its strong callback edge. The weak view reports an
absent target after disconnection. This model also prevents reuse of
an old disconnected reference for a new callback-free request.

## The two passes

The order follows the [CPython 3.13.15 cyclic collector](https://github.com/python/cpython/blob/v3.13.15/Python/gc.c#L1412-L1433).

1. Compute the unreachable set using [tracing](tracing.md). Disconnect
   a link if either its reference or its target is in the set.
2. Select callbacks from the pre-clear registry. A previously connected
   reference qualifies only when it is itself reachable, its target
   is unreachable, and it has a listener. Publish all disconnections
   before calling the first listener.
3. Run the listeners. Each invocation sees its own reference as dead.
   The listener may return a value, raise an unraisable exception,
   or change the object graph. Release the temporary roots for each
   callback before proceeding to the next one.
4. Run finalizers. Recompute reachability, clear affected references
   without callbacks and sweep the remaining garbage.

The [selection rule](https://github.com/python/cpython/blob/v3.13.15/Python/gc.c#L763-L882)
proves that both members of a scheduled pair are reachable, that no
reference is scheduled twice, and that a silent pass has no jobs.
The implementation supplies the order of eligible callbacks and the
graph projection used for tracing. This is a full-graph profile.
Generation boundaries and legacy uncollectable objects are outside it.

## Iris resources

[The cyclic registry](../theories/Iris/CyclicWeakrefs.v) combines
immutable origin information with an authoritative grow-only set.
`was_disconnected` is persistent proof about a reference. It says
nothing about whether its target is still alive. The registry is
separate from the graph authority so a proof can frame it around
ordinary graph changes.

[CyclicNotifications](../theories/Iris/CyclicNotifications.v) roots the
reference and its listener independently. The dispatcher consumes the
callback result on success, passes any raised exception to the
unraisable reporter and returns both temporary roots. The independent
listener root is a logical lifetime guarantee that a binding may
justify using the strong edge from the held reference.

[CyclicFinalization](../theories/Iris/CyclicFinalization.v) supplies
registration while finalization resources are active and a silent
second pass that recomputes the set from the current graph and roots.

## A resurrected target

The [combined resource proof](../theories/Iris/WeakResurrection.v)
starts with a closed two-object cycle. Object 1 has a finalizer,
and weak reference 3 points to it. During the first pass the
listener receives reference 3 after disconnection and returns that
same object as an owned result. The driver releases that result
independently of the scheduled roots.

The finalizer retains object 1 and raises. After error handling a new
reference 4 is created. The silent pass preserves the resurrected
cycle. Promoting 3 now reports absence, while promoting 4 yields
another root for object 1. Separate checks show that the reference
itself becoming unreachable suppresses its callback, and that a
fresh listener on a still-unreachable target is silently cleared.
