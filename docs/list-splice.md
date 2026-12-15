# List slice replacement in the shared sequence store

The [graph implementation](../theories/Iris/SpliceClient.v) proves the
language-independent `PyList_SetSlice` contract. The operation has
three phases. Its exception state and the current list travel through
all three.

## Prepare the input

A null input requests deletion. Assigning a list to its own slice
takes a snapshot of the old contents. That copy can fail. A separate
exact built-in list or tuple supplies its published contents. For
any other object, [the dispatcher](../theories/Iris/SplicePreparation.v)
requires a conversion contract. The converter can call back into
the target or raise after mutating it. On success it supplies live
replacement items and a current, published list row.

The [example iterable](../theories/Iris/SpliceIterator.v) appends
itself to the receiver before it yields itself or raises. The example
handler is registered for a particular identity. It gives no facts
about the behavior of an arbitrary object. This profile keeps the
outer inputs rooted and assumes no additional effects from destroying
a conversion temporary after assignment.

## Commit or report failure

The worker clips both bounds against the **current** row after
conversion. Negative bounds in this direct list API clip to zero.
A reversed range selects no items. The resulting length equals the
current length plus the replacement length minus the number removed.

The [space policy](../theories/Runtime/GraphSplice.v) follows the
structure of the [CPython 3.13.15 assignment worker](https://github.com/python/cpython/blob/v3.13.15/Objects/listobject.c#L902-L1026).
Up to eight removed pointers can use its stack buffer. More can
require an allocation even without a size change. A size change can
also require a resize. Empty output takes the clear path directly.
A failed allocation preserves the post-conversion world and installs
the reserved exception. The policy records these choices without
modeling byte buffers or allocation addresses.

## Release after commit

[Bulk replacement](../theories/Iris/SequenceSplice.v) gives each
removed edge an independent temporary root and updates the sequence
row and object record together. The [drop loop](../theories/Iris/GraphDrain.v)
consumes those roots in reverse order. Each callback sees the
installed row, any changes by earlier callbacks, and every later
occurrence still rooted. This also protects duplicate identities.
A one-element cleanup reduces to one ordinary item release.
[RootDrain](../theories/Runtime/RootDrain.v) proves that splitting the
loop keeps the entire suffix rooted while the prefix is released.

## Examples and the C boundary

[SpliceExample](../theories/Iris/SpliceExample.v) runs the combined
implementation with the [finalizer at the last release](list-finalizer.md).
It verifies successful and refused self copies, deletion of two
occurrences of one object, conversion failure after mutation, and
clipping after an append. It also checks that replacing the first
two items releases them in reverse order and that the finalizer can
append to the new row before the call returns.

[The C proof](../examples/sequence/Splice.v) specializes the existing
generated forwarder to this profile. It retains both legal release
outcomes when the caller lacks root counts, and the allocation failure
case when the public contract does not determine capacity. A source
that raises after appending always leaves that append visible.
[The native checks](../examples/sequence/check_sequence.py) cover
reentry, duplicate references, both sides of the eight-item boundary
and a full clear. The graph proofs require a separate representation
argument to verify concrete C storage.
