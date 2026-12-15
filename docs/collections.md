# Collection clients

## Private list and tuple construction

`Iris.Construction.run_one` proves the common list and tuple path in
`examples/construction`. The client allocates one vacant slot, checks the
result, acquires a new reference to its input and transfers that reference
to the setter. An in-bounds vacant slot makes the write infallible for a
private builder. The input loan survives either outcome. Allocation failure
returns before acquiring the extra reference.

The general setter consumes the incoming reference even on rejection.
An attempt to modify a shared tuple can fail before inspecting the index.
A vacant slot and a slot holding Python's `None` are distinct states.

`Iris.ConstructionStorage.publish_with` derives the publication rule from
`Iris.SequenceStorage.ready_view`. The complete private payload already
determines the array contents. The rule exposes a root and lets a runtime
retain its representation and payload evidence without changing the world
or pending exception. This theorem covers publication of private builders.
Creation of a shared empty tuple needs its own storage rule.

## Mutation and callbacks

`Iris.Mutation.run_append_reverse` composes a checked append with reversal.
Success establishes the newly appended item at the head, followed by the
reversed original contents. A failed resize skips the second call. The native
example covers a list passed as its own item and a list subclass with
overridden methods.

`Iris.CollectionCall.run_after_clear` passes the world after finalizers to
the next call. The examples exercise two consequences on CPython 3.13.15.

* `PySet_Clear` followed by `PySet_Pop` may succeed when dropping an entry
  inserts a replacement. The caller proves that the receiver remains a
  mutable set across the clear.
* `PyDict_Clear` followed by `PyMapping_Keys` can return keys inserted by
  finalizers. A subclass can also override `keys`, mutate the dictionary
  and raise an exception. See `Objects/abstract.c` lines 2463–2504 for
  the distinction between exact dictionary storage and method dispatch.

`Iris.Collections.run_mapping_exact` lets a client use dictionary projection
semantics once it proves the receiver is an exact dictionary.
`Iris.Collections.run_reuse_tuple` shows that converting an exact tuple to
a tuple preserves identity and the runtime world. The binding returns a
new owned reference even when the object is reused.

## Indexed reads and slices

Concrete list and tuple access tests the supplied index directly.
`Iris.Array.run_hit` exposes a current borrow in the unchanged world.
An owned read additionally transfers a root. `run_promote` justifies the
tuple client's immediate `Py_XNewRef`, and `run_retain_set` justifies
retaining an item before the stealing `PyList_SetItem` call.

Abstract indexing checks the item slot before attempting to adjust a
negative index. `Runtime.SequenceIndex.known_length` adds a known length
once, so an index of −5 with length 4 reaches the callback as −1.
The read and write rules pass on the post-length world. A length exception
skips the item callback. With no length slot, the index is unchanged.

A full slice of an exact tuple and a fast conversion of an exact tuple or
list both return an owned alias. For list slice assignment, the replacement
iterable can first mutate the target. `Iris.Slices.replacement` records the
target length after preparation and the change in length at the commit.
A finalizer can observe that change and mutate the list again. The regression
tests in `examples/sequence` cover both opportunities for reentry.
