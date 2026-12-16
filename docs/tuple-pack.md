# Packing references into a tuple

`PyTuple_Pack(2, x, x)` needs one live input and places two references
in the result. This example separates the arguments a call reads from
the permissions its caller supplies.

[`covers loans actual`](../theories/Iris/ArgumentList.v) requires a witness
for every handle and logical object identity in the actual list. A witness
can justify more than one position. The caller gets its original resources
back, in the same order, on success and on failure. The [C binding](../theories/CAPI/TuplePack.v)
also checks for a non-null pointer and requires that the count is a
`Py_ssize_t` equal to the number of variadic arguments.

## Construction and publication

The [runtime relation](../theories/Runtime/TuplePack.v) follows
[the pinned implementation](https://github.com/python/cpython/blob/v3.13.15/Objects/tupleobject.c#L155-L179).
The zero-length case returns the existing empty tuple. For a nonempty
argument list the operation allocates a private tuple, fills its slots
in order and publishes it. No Python callback runs between acquiring
the individual references and publication. Allocation can fail before
any input is retained.

The [Iris update](../theories/Iris/TuplePack.v) builds the result from
the sequence store. The proof uses liveness of the supplied roots to
install all the edges. A second reference to the same object in the tuple
requires no duplication of the caller's root. Publication produces a new
root for the tuple and a fact about its complete contents.
`index_after_pack` relates this fact to an indexed read.

## A graph implementation with a size limit

[The executable policy](../theories/Runtime/Packing.v) uses a cached
empty tuple and a per-allocation limit. For a nonempty request within
the limit, the policy selects an identity outside the graph domain,
fills the private slots and publishes the tuple. Over the limit, it
leaves the sequence store unchanged and sets the allocation exception.
`refines` proves that each prediction satisfies the original relation
when the tuple class, singleton and supplied objects are available.

The [Iris implementation](../theories/Iris/Packing.v) checks the count,
decodes each handle under a temporarily opened loan and
[builds the result](../theories/Iris/PackBuilder.v). The
[logical execution](../theories/Iris/PackExecution.v) establishes the
same result for arbitrary argument lists covered by the input roots.
The two proof layers let a client use the portable contract or reason
about the exact identity and error policy of this implementation.

[One complete execution](../examples/tuple_pack/Execution.v) starts
with an initialized list and gets the empty tuple twice. Both results
own a root to the same singleton. Next the example packs the list
twice, [releases the original list root](../theories/Iris/PackProjection.v),
acquires a new root from the second tuple slot and drops the tuple
root. Finally, a three-slot request exceeds the two-slot limit. All
caller roots survive that failure. This example defers collection
after a root is dropped.

## Clients

The [generated C proofs](../examples/tuple_pack/Proof.v) use
[checked call shapes](variadic.md) for zero, one and two arguments,
including a client that loads the same local twice. The
[native tests](../examples/tuple_pack/check_tuple_pack.py) check object
identity, count both new references on CPython and use a weak reference
to check that a single surviving tuple keeps the element alive. A second
test retains a tuple element, then observes that it outlives the tuple.

[The linked client proofs](../examples/tuple_pack/Graph.v) use a
[typed entry link](../theories/CAPI/PackLink.v) and a stable table of
opaque pointers.
[The decoder](../theories/CAPI/CheckedList.v) requires a table entry for
every argument word, even on allocation failure. `pack_domain` proves that
this precondition excludes null and leaves all valid calls unchanged.
The empty client gets the singleton's exact address.
The repeated client gets the fresh tuple address or null with the
allocation error pending. The proof that an actual foreign body
realizes this link remains an implementation obligation.


## Keep an element and release the tuple

The [C client](../examples/tuple_pack/tuple_pack.c) `client_project`
packs two occurrences of a single input. If packing succeeds it calls
`PyTuple_GetItem` and promotes the borrowed result with `Py_XNewRef`
before releasing the tuple. This ordering lets the client return an
owned element after the temporary is gone. A null lookup result passes
through promotion unchanged, and the release runs with the indexing
error pending.

The [portable client proof](../examples/tuple_pack/Proof.v)
`wp_project_client` relies on the contents guaranteed by tuple packing.
It [composes the two operations](../theories/Iris/PackIndex.v) under an
arbitrary release relation. Any reentrant changes allowed by that relation
appear in the final state. The [graph specialization](../examples/tuple_pack/Projection.v)
`wp_project_graph` uses deferred collection. Its
[three outcomes](../theories/Runtime/PackIndex.v) are exact.

* A budget below two causes an allocation error before any indexing.
* With sufficient budget, index zero or one returns the original pointer
  with an independent root. The caller also keeps its original root.
* Any other index, including a negative index, sets the bounds error.

Four entry links relate the C calls to logical graph operations for
[packing](../theories/CAPI/PackChecked.v),
[borrowing](../theories/CAPI/ArrayBorrow.v),
[promotion](../theories/CAPI/RootPointer.v) and
[release](../theories/CAPI/HandleDrop.v). An implementation returning
a pointer that C can test must also supply the required memory permission.
The API proofs leave the bodies of those foreign entries as separate
obligations.

The native client checks identity, reference counts and lifetimes after
both successful projections. Invalid indices cover both ends of the
signed range and confirm that no reference escapes on error.
