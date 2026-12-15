# Tracing the object graph

[Runtime/Tracing.v](../theories/Runtime/Tracing.v) computes a set of
marked objects and the records that can be retired together. The
input is a finite object heap and a multiset of live roots. A closed
heap guarantees that every strong edge points to a live object.

`mark_loop` keeps two sets, the objects already discovered and those
already scanned. Each step chooses one discovered, unscanned object
and follows its class, class bases or tuple items, attributes and
extra strong edges. It stops when there is nothing left to scan.
The heap domain bounds the number of steps even with duplicate
roots, repeated edges, cycles and tombstones.

`mark_exact` proves both directions of the correspondence between
computed membership and a path from a root. The proof maintains that
every discovered object is reachable and every edge out of a scanned
object leads to a discovered object. The size bound guarantees that
no discovered object remains unscanned when the fuel runs out.

## Sweeping

`candidates` contains every live, unmarked record and excludes existing
tombstones. `sweep` retires these identities simultaneously. Theorems
show that the result is closed, retains exactly the reachable objects,
preserves every root path and is unchanged by a second sweep.

[Iris/Tracing.v](../theories/Iris/Tracing.v) provides two rules.

- `trace_collect` needs full record permissions for the computed
  candidates. Other clients can still have read shares of survivors.
- `trace_sweep` starts with all record permissions, partitions them
  using the computed set and returns the survivor permissions. In
  both cases the retiring objects yield persistent tombstones.

The trace describes a stable graph. Bindings must account for all
strong edges and logical roots, discharge outstanding cleanup
obligations and recompute after arbitrary graph or root changes.
`rescued_descendant` proves that adding a root before a fresh trace
also protects every object reachable from it.

## Weak references

[Iris/WeakTracing.v](../theories/Iris/WeakTracing.v) combines the
exclusive graph rule with the [weak registry](weak-storage.md).
A weak target contributes no strong edge. A listener does, so a
listener that captures the target can keep it alive.

For a surviving weak reference whose target was retired,
`trace_and_claim` detaches the listener from its record and returns
the two roots required by [callback delivery](../theories/Iris/WeakCleanup.v).
A later collection cannot retire either the listener or the weak
reference while the job is pending. This particular rule uses a
post-retirement notification profile. The binding chooses the
registration order and which pending jobs to deliver.

The Rocq examples compute the results for a cycle with and without a
new root, and for a target shared between a weak reference and a
proxy with and without prior promotion. This executable model provides
one sufficient policy for reclamation. It does not depend on a
particular native reference count, GC header, generation or address.
