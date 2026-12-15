# Sequence conversion and shared tuple identities

`Runtime/SequenceSnapshot.v` chooses a route for three conversion APIs.
The input includes a dictionary and sequence heap, a candidate allocation
slot and the identity reserved for the canonical empty tuple.

| Operation | Receiver | Selected behavior |
| --- | --- | --- |
| `PyList_AsTuple` | List family, including a subclass | Copy stored elements into a tuple |
| `PySequence_Tuple` | Exact tuple | Acquire another reference to the receiver |
| `PySequence_Tuple` | Exact list | Copy its stored elements into a tuple |
| `PySequence_List` | Exact list or tuple | Copy stored elements into a new list |
| `PySequence_List` | Exact dictionary | Copy its live keys in insertion order |
| Generic sequence operation | Other receiver | Delegate materialization to the supplied effect |

Empty list payloads use the canonical tuple when it is already present.
The graph implementation can also populate that slot on first use.
CPython 3.13.15 supplies the empty tuple in advance. See
`_PyTuple_FromArray` in `Objects/tupleobject.c` and `PyList_AsTuple` in
`Objects/listobject.c`.

## Ownership and callbacks

The shared-object route checks liveness and acquires a fresh caller root
for the same identity. The copy route uses the
[bounded allocator](dictionary-factory.md), retaining the receiver's
references as edges from the result. It installs the reserved exception
when no slot is available. Direct copying assumes a stable snapshot.
These are logical identities and roots, independent of C addresses and
reference-count representations.

The fallback can mutate the world and fail. A successful result must
be an exact list or tuple of the requested family. It covers all
unmodeled routes, including set and dictionary-view specializations of
`_list_extend`. `Iris/SequenceConversion.v` implements one instance for
known finite, side-effect-free sources using their emitted elements.
It abstracts iterator acquisition, capacity hints and per-step cleanup.

`SequenceConversionExample` constructs a list from dictionary keys, copies
it to a tuple, acquires another reference to that tuple and converts it
back to a list. The Iris proof keeps two independent roots for the same
tuple. Another case creates and then reuses the empty tuple. A checked
subclass stores two objects and yields only itself during iteration. The
C client proofs in `examples/collections/Conversion.v` distinguish these
results and cover an exhausted allocation slot.

Native tests in `examples/collections/check_collections.py` check tuple
identity and reference counts, self-referential storage, independent list
copies and the subclass's `__iter__` and `__len__` order. The direct list
API bypasses both callbacks.
