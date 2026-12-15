# Reading list and tuple slices

[GraphSlice](../theories/Runtime/GraphSlice.v) specializes the direct
`PyList_GetSlice` and `PyTuple_GetSlice` operations to the same store
as [slice assignment](list-splice.md). The input must have the
appropriate published payload. A subclass can supply such a row
even when it overrides `__getitem__`, `__len__` or `__iter__`.
The general `PySequence_GetSlice` operation can dispatch to Python
and has its own contract.

* [Lists](https://github.com/python/cpython/blob/v3.13.15/Objects/listobject.c#L699-L750)
  yield a fresh list even when the selected segment is empty.
* [Tuples](https://github.com/python/cpython/blob/v3.13.15/Objects/tupleobject.c#L373-L438)
  retain the input for a whole slice of an exact tuple. A runtime
  can register an exact empty tuple for empty results. Other slices
  allocate a fresh tuple.
* Both direct operations clip negative bounds to zero. A reversed
  interval yields an empty segment.

## References and failure

The [copy worker](../theories/Iris/GraphCopy.v) may retain a live
identity, build a fresh sequence from live items or report a live
exception. It borrows the input items from the graph. Every occurrence
in the new payload contributes an edge, including repeated items,
and the caller gets one new root. The queue and its saved roots
remain intact. Fresh allocation takes the next unused identity
from the reserve. When the reserve is exhausted the worker installs
the configured memory error without changing the graph.

[The implementation](../theories/Iris/GraphSlice.v) proves the
language-independent getter contract using that worker. The cache
assumption requires a live, exact empty tuple in the input store.
The proof preserves its row. This models a runtime with a stable
cache identity and no reentry during allocation. It makes no
assumption about physical immortal reference counts or uniqueness
of empty tuples in an arbitrary starting graph.

## Cases

[The counted examples](../theories/Iris/GraphSliceExample.v) copy
two references to the same item, overwrite the first slot in the
source, and acquire the original item from the copy. In a second
example a full tuple slice and an empty slice each acquire a distinct
root while there are no free identities. A proper nonempty slice
then raises. [The generated C client proofs](../examples/sequence/SliceRead.v)
give the corresponding result handles or null and a pending error,
assuming the profile's API contracts.

[Native checks](../examples/sequence/check_sequence.py) cover
subclasses, repeated references, fresh empty lists and tuple aliases.
For a reversed tuple slice they keep the low bound within the array
or one past its end. The pinned `tupleslice` computes
`a->ob_item + ilow` before passing a zero count to the array helper.
The larger low bound in `beyond_end` tests only the mathematical
slice operation. Verifying that pointer calculation requires a
separate argument about the C implementation.
