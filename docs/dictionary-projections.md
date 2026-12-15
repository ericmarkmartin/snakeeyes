# Dictionary and mapping snapshots

[The bounded container allocator](dictionary-factory.md) supports the
storage paths of `PyDict_Keys`, `PyDict_Values` and `PyDict_Items`.
`Runtime/ProjectedList.v` constructs plans in insertion order, skipping
deleted slots. Keys and values each need one new list. Items additionally
need a fresh two-element tuple per live row. `Runtime/PlannedShapes.v`
proves that successful plans have pairwise distinct identities, avoid live
input objects and preserve every intermediate allocation's contents.

`Iris/DictProjection.v` implements these plans and the appropriate
language-independent collection contracts. There is one new caller root
for the list. Its edges retain the tuples, which in turn retain their keys
and values. A stronger rule also returns exclusive payload permissions
for the created records and preserves the caller's source fraction.
`DictProjectionExample` removes all entries and drops the original source
root after taking an items snapshot. Every key and value remains reachable
through the list, including a value referring to the source. Separate tests
cover insufficient tuple space, duplicate tuple identities and an
unavailable result slot. Failure preserves the heap and installs the
reserved exception.

## Mapping dispatch

For `PyMapping_Keys`, `PyMapping_Values` and `PyMapping_Items`,
`DictionaryDispatch` reads the current exact-dictionary test under the
store authority and passes the world to one branch. An exact dictionary
uses storage. Other receivers use the supplied method and list conversion
effect. That effect can mutate the world, raise, or produce an exact list
with arbitrary contents. The example implementation of `items()` returns
a list containing the receiver itself. The generated C proofs in
`examples/collections/Projection.v` specialize both dispatch cases,
including a callback failure with its own final world.

CPython 3.13.15's `method_output_as_list` in `Objects/abstract.c` can reuse
an exact list. For other results it acquires an iterator and materializes
a list, so even a list subclass can cause further calls. Native tests cover
identity, conversion of a list subclass, and mutation followed by an
exception during iteration. The method effect abstracts these steps.

The allocator here reads a stable source snapshot. CPython's
`keys_lock_held`, `values_lock_held` and `items_lock_held` in
`Objects/dictobject.c` allow allocation to resize a dictionary and restart
their reads. The general collection relation distinguishes the source
world and the snapshot world for this reason. Applying this stable
specialization to a concrete runtime requires ruling out observable
reentry during allocation.
