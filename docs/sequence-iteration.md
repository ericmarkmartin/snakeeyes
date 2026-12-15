# Building a sequence from an iterator

CPython 3.13.15 has distinct iterable paths for `PySequence_List` and
`PySequence_Tuple`. The examples use the two Stable ABI wrappers already
in `examples/collections/collections.c`. The model also composes with the
[graph-backed fast paths](sequence-conversion.md).

| Stage | List | Tuple |
| --- | --- | --- |
| Destination | Obtain a fresh list before acquiring the iterator. | Allocate after estimating the size. |
| Iterator | Save the next slot immediately after opening. | Read the slot on each advance. |
| Estimate | Call on the source, default 8. | Call on the source, default 10. |
| Worker failure | Release iterator, then the list. | Clean up the partial tuple inside the worker, then release iterator. |
| Success | Release the iterator and keep the new list. | Release the iterator and keep the worker's tuple. |

These orders follow `PySequence_List` and `PySequence_Tuple` in
`Objects/abstract.c` and `list_extend_iter_lock_held` in `Objects/listobject.c`.
A saved next slot can itself be a dispatch function that consults mutable
class state. Saving the slot does not freeze the behavior of Python code.

`Runtime/WithIterator.v` and `Iris/WithIterator.v` stage acquisition,
a read-only snapshot, [estimation](length-hints.md), worker invocation and
release. The worker receives evidence that the input is reachable by
successful calls through the preceding stages. A callback can update the
world, including while releasing a temporary with an exception pending.
`Iris/OnError.v` provides a reusable rule for releasing the destination
only on failure.

The two `SequenceIterator.v` modules give the branch-specific relations
and ownership proofs. The list worker extends an already owned list. The
tuple worker owns its partial destination until it returns a full tuple or
reports failure. [The transfer loop](array-drain.md) refines the worker contract with
individual yields, ownership transfer and separate finish and cancel paths.

`Iris/SequenceIteratorLink.v` publishes the logical result and connects
the worker to `Iris/SequenceSnapshot.v`. The caller supplies a shape
proof for successful iterable results in the final world. The surrounding
collection model still controls exact-array tests and the choice of list
fast paths.

The two `IteratorProgram.v` modules implement the protocol with
deterministic primitive callbacks and the existing object pool. The two
`SequenceIteratorExample.v` modules exercise both cleanup orders, late
capture detection, reentrant clearing and aliases. In one example the
source, iterator, bound callable and invalid result all denote the same
object. The three temporary references are released independently and
the caller keeps the original reference. The example worker records the
hint it receives and scripts its outcome. Its pool reserves the possible
result identities in advance.

`examples/collections/Iteration.v` specializes the generated C client
proofs to these routes. The native regression observes release order with
finalizers on an iterator and its first yielded item. It removes the
iterator from the failing Python frame before raising so that the
traceback does not keep the iterator alive. It checks underestimated,
exact and overestimated sizes, and separately checks alias reference
counts and failure before the first advance.
