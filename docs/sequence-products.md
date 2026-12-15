# Sequence products and reentrant list clearing

For a published list or tuple, concatenation and repetition copy object
identities. The graph can contain several edges to the same object.
[SequenceCopies](../theories/Runtime/SequenceCopies.v) proves the result
length, the membership criterion and lookup at any position within any
copy. Counts at or below zero produce no elements.

[SequenceDispatch](../theories/Runtime/SequenceDispatch.v) supplies a
profile for direct slots of exact built-in lists and tuples. A published
payload and a matching class identity justify this specialization. A
private builder alone is insufficient. Unknown operand combinations and
subclasses keep the supplied model's operation relation.

| Case | Storage and ownership |
| --- | --- |
| Ordinary list product | Allocate a fresh published list and issue one result root |
| Fresh tuple product | Initialize all elements privately, then publish the immutable tuple |
| Exact tuple repeated once | Return another owned reference to the same tuple |
| Exact empty tuple concatenated on the left | Issue another owned reference to the right tuple |
| In-place list growth | Require full shape ownership and issue another root for the list |
| In-place repetition by zero or less | Detach the old elements and run releases before returning the list |

The runtime supplies the built-in class identities, a canonical empty
tuple, the maximum length and the allocation and release effects.
The size bound excludes successful allocations whose requested element
count overflows. Allocation can also fail within the bound. The C
specialization uses the target's maximum signed `Py_ssize_t`.

## Callback order

[CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Objects/listobject.c#L853-L886)
makes a list empty before dropping its old references in reverse order.
[SequenceClear](../theories/Iris/SequenceClear.v) transfers each detached
edge into a separate temporary root. Each release receives its own root
and the current world. The proof of `clear_repopulates` starts with two
items. The second item's finalizer appends a value to the empty list.
The first item's release sees that new value. The final list still
contains it when the caller gets the result reference.

## From storage to clients

[SequenceProducts](../theories/Iris/SequenceProducts.v) builds fresh
results from live edges and proves that a caller may borrow and root a
chosen element from any repeated block. Self-concatenation uses one
exclusive shape fact. [SequenceMaterialization](../theories/Iris/SequenceMaterialization.v)
connects those ghost updates to successful direct operations. The
clearing case uses a separate proof with an explicit release binding.

[Generic client rules](../theories/Iris/SequenceDispatch.v) specialize
the sequence contracts. [The generated C forwarder proofs](../examples/sequence/Products.v)
recover the tuple alias, the pending allocation error on overflow, and
the precise reverse-order release relation after list clearing.
[Native cases](../examples/sequence/check_sequence.py) check those
observations against CPython. The dispatcher and graph proofs use the
abstract effects supplied to the contracts. A concrete implementation
still owes the representation and callback proofs.
