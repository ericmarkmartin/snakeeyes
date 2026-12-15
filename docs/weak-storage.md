# Weak associations and notification roots

[Runtime/WeakStorage.v](../theories/Runtime/WeakStorage.v) gives the
[weak reference contracts](../theories/Runtime/Weakrefs.v) a graph
interpretation. A registry remembers a weak reference or proxy's kind
and target ID. The object itself has strong edges to its class and any
registered callback. The weak association adds no strong edge to its
target. A callback that itself retains the target can still prevent
collection.

The registry records stable logical identities. A historical association
can survive retirement of either object. Looking through a live weak
reference checks the target in the current object graph. The graph
profile commits to permanent retirement before notifications. The more
general cleanup relation can also describe earlier detachment, including
a runtime that must still consider resurrection.

## Borrowing and promotion

In [Iris/WeakStorage.v](../theories/Iris/WeakStorage.v), `weak_origin`
is persistent. It establishes the identity originally associated with
a weak reference. A caller still needs the reference itself to be live.

* `borrow_target` reads the current target without changing any roots.
* `acquire_target` inspects the target and issues a strong root in one
  update if it is still live. `promotion_blocks_collection` proves that
  a proposed collection group containing that object cannot satisfy
  the collector's root exclusion condition.
* `collect_weak_group` retires an isolated group. All weak references
  to a retired member then see it as dead. The borrowed API maps a dead
  result to Python `None`. The acquiring API returns no reference.

`Aliases.promote_release_notify` constructs a notifying weak reference
and a callback-free proxy for a shared target. It promotes a reference,
releases it, retires the target and observes death through the proxy.
`claim_listener` then takes independent roots for the weak reference
and callback before removing the callback edge.

## Delivery and error handling

[Iris/WeakCleanup.v](../theories/Iris/WeakCleanup.v) proves
`implement_weak_cleanup` by composing binding contracts. The caller needs
deallocation permission. The binding saves any incoming pending
exception and provides the list of scheduled notifications at detach.
Before every invocation the proof reestablishes that the weak
reference is dead and that no weak alias still resolves to the target.

A callback's return value is released. A raised error is reported as
unraisable with that callback as its context. Both paths continue to
the next scheduled job. The batch retains all callback and weakref
roots until delivery finishes. Failure to prepare the batch instead
reports an unraisable error without a callback context. Both paths
restore the incoming exception.

The binding chooses the notification order and proves the detach,
call, reporting and release effects. These rules do not verify a
particular collector, locking scheme or physical reference count.
