# Retiring a private list or tuple

The [finite iterator implementation](graph-collection.md) defers collection.
A call to `Py_DecRef` spends one root. A later graph step can remove an
isolated temporary once its payload is fully available. The model records
a tombstone in the object heap and removes the row from the sequence
table. The identity cannot be used for a later snapshot.

## When retirement is possible

`Iris/SnapshotRetirement.v` proves the update on the two authoritative
maps. It requires the full payload share, so an outstanding structural
borrow must be returned first. There must be no remaining root for the
object and no edge from another object to it. A self-edge alone would
not block the update. The resulting persistent witness rules out a future
root or payload row under the same logical identity.

`Iris/GraphReclaim.v` checks these conditions against all roots in the
finite iterator model, including retained and unread occurrences and the
exception indicator. It also excludes the source, class and exception
reserves. A new snapshot satisfies these conditions after its sole root
is spent because every item and all preexisting edges referred to the
older graph.

The `collect_promoted` proof splits a read permission, promotes the
selected occurrence to a new external root and restores the permission.
After the container is released and retired, the caller still has the
selected root. The proof permits repeated occurrences and an item that
aliases the original source.

## Two conversions on a single source

`collect_temporary` follows the exact root accounting for
`client_remaining_list`. The second conversion encounters an empty queue.
Its fresh result has no items, so there is still no incoming edge to the
first tuple. A failed second conversion also permits retirement, with
the indicator root preserved. `Iris/SnapshotRetirementExample.v` builds
the initial graph and proves the successful, exhausted-reserve and late
resize cases, plus the duplicate and aliasing item examples.

This is a separate collection step for an implementation with deferred
reclamation. It removes the container's outgoing edges and leaves the
other object rows available for future steps. It makes no claim about
when CPython will free memory, run finalizers, recycle addresses or
collect cycles.
