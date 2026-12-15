# A set implementation over the object graph

The mutable set model implements `PySet_Add`, `PySet_Contains`,
`PySet_Discard`, `PySet_Pop` and `PySet_Clear` in language-independent
Iris. It shares the API contracts and client bodies used by the
[CPython insertion and cleanup traces](set-insertion.md).

This implementation gives the five operations a small executable model.

* All keys have the same valid hash and compare by identity. Distinct
  residents take the collision path and compare unequal. Hashing and
  comparison never mutate the graph.
* A linear scan starts at bucket zero. A prefix of resident keys and
  tombstones ends at the first unused bucket. At least one unused bucket
  exists at each public boundary.
* Growth always succeeds and extends the existing table. It leaves
  tombstones and positions unchanged. The allocation token changes.
  Root release defers collection. There are no user finalizers.
* A distinguished set owns a mutable table. A reserved exception object
  serves as the empty-pop error. Its class and payload are abstract.

## What the pure reductions establish

`Runtime/LinearSearch.v` proves lookup and slot selection together by
induction on the remaining prefix. It derives the direct scan from the
generic probe and insertion relations. A table can contain many
tombstones. Only the last one visited is reused and a matching key
takes precedence over every vacancy.

`Runtime/LinearAdd.v` proves the exact state after insertion and shows
that a following membership check succeeds. An existing key leaves the
world unchanged. A fresh key contributes one edge. The resize decision
uses the post-publication fill count, so a temporarily full table is
admissible between the link and the resize. The public result regains
the spare-bucket invariant.

`Runtime/SetResident.v` connects an active table row to a unique physical
bucket and proves that the circular pop scan fails exactly when no
resident remains. `Runtime/LinearRemoval.v` proves the cursor and edge
changes for discard, pop and clear. Clear detaches all keys and restores
the small table while preserving the cursor.

## Ownership and execution

`Runtime/SetStorage.v` and `Iris/SetStorage.v` add a set map to the
[sequence and dictionary store](dict-storage.md). One authoritative
object graph accounts for strong edges and caller roots. The payload
maps have disjoint domains. A fractional set fact agrees with both its
table and its graph record. The example runtime keeps a full fact for
one target, so updates can change that record.

`Iris/SetExchange.v` accepts a table edit only if the old edges plus
incoming roots are a permutation of the new edges plus outgoing roots.
This counts occurrences, including aliases. Insertion transfers a
temporary root into the table or releases it on a duplicate. Pop returns
the former edge as a caller root. Discard releases that root. Clear
returns one temporary root per old key to the generic release loop.

The reachable commit rule in `Iris/SetAdd.v` carries the actual hash
and successful search to the write. This lets the backend prove that
a selected slot is within the allocated table. The original commit
interface still implies this rule.

`Iris/SetQuery.v`, `Iris/LinearAdd.v` and `Iris/LinearRemoval.v` implement
the public Iris contracts. `Iris/SetRealization.v` and `Iris/SetRun.v`
extract witnesses and resources by Iris updates. A successful pop
exposes the returned handle and its new root.

`Iris/SetExample.v` allocates the graph and exercises both a colliding
insertion and a duplicate. The reserved exception is itself a key with
an independent caller root. The proof clears the table, tests membership,
discards twice, reuses the hole, pops successfully, then observes and
clears the exception from a second pop. The original roots and the
reference returned by pop all survive.

`examples/mutation/SetStorage.v` specializes the generated Caesium clients
to these pure reductions. Its WP proofs assume the C entry points
implement the corresponding contracts. The logical execution proof
uses a separate binding. A concrete C or Rust implementation would
still have to justify its own representation and call boundary.


## Counting after updates

`Runtime/SetCount.v` reads the number of resident keys through the same
bounded count conversion as tuples. A hit on insert preserves the
count. A miss increases it by one. Discard decreases it only for a hit.
The profile assumes that the resulting size fits in `Py_ssize_t`.
`Iris/SetCount.v` implements the direct `PySet_Size` read, including for
graphs with tombstones.

`KeyedSize` composes a status-returning update with a direct payload
read. The precondition requires a valid view after each successful
update. On error the caller keeps the post-update world and pending
exception, and the size routine is never invoked. `Iris/SetMeasure.v`
realizes both compositions over the linear implementation.

`examples/length/SetCount.v` proves the direct read on its generated
client. `examples/mutation/Measure.v` verifies two-call C clients for
add and discard. It also replays the callback trace where a successful
insertion leaves zero residents, and the failed resize that leaves the
fifth key linked. In the latter proof no assumption about a working
size entry point is needed. Native tests include a set subclass with a
throwing length override, a hash callback that inserts two other keys,
and a callback error after those side effects.
