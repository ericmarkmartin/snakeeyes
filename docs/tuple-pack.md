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

## Clients

The [generated C proofs](../examples/tuple_pack/Proof.v) use
[checked call shapes](variadic.md) for zero, one and two arguments,
including a client that loads the same local twice. The
[native tests](../examples/tuple_pack/check_tuple_pack.py) check object
identity, count both new references on CPython and use a weak reference
to check that a single surviving tuple keeps the element alive.
