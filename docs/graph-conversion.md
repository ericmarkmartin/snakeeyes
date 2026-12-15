# Sequence conversion in the shared graph

[GraphConvert](../theories/Runtime/GraphConvert.v) selects a conversion
using the receiver's row and class. Exactness requires the configured
class for that payload kind. A successful conversion gives the caller
one owned reference while preserving the receiver's root.

| Call | Direct input | Result |
| --- | --- | --- |
| `PyList_AsTuple` | Any published list row | Copy its stored items into a tuple |
| `PySequence_Tuple` | Exact tuple | Retain the receiver |
| `PySequence_Tuple` | Exact list | Same operation as `PyList_AsTuple` |
| `PySequence_List` | Exact tuple or list | Copy into a fresh list |
| `PySequence_Fast` | Exact tuple or list | Retain the receiver |

These choices follow the [3.13.15 sequence functions](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L2039-L2171)
and [list conversion](https://github.com/python/cpython/blob/v3.13.15/Objects/listobject.c#L3204-L3217).
The [copy worker](graph-slices.md) preserves all unread and retained
iterator roots. In particular, copying a list built by an earlier
conversion does not advance a second iterator.

## Other inputs

For `PySequence_List` and `PySequence_Tuple`,
[the Iris dispatcher](../theories/Iris/GraphConvert.v) requires an
iterator service on remaining inputs. It can reenter, choose a
different snapshot and change the heap, subject to the supplied
materialization relation. It returns the borrowed root and the updated
store, including a fresh root for a successful result or a pending
exception on failure. An invalid input to `PyList_AsTuple` is outside
that function's precondition.

[ConvertIterator](../theories/Iris/ConvertIterator.v) instantiates
that interface with [the queue implementation](graph-collection.md).
The configured source is its own iterator. Other inputs that need
iteration have a configured acquisition failure in this profile.
A successful conversion of an exhausted stream can retain the cached
empty tuple. A zero length hint needs no new identity in that case.
A nonzero estimate can require initial workspace before a successful
trim to zero. The reserve and error schedule are abstract resource
policies. They do not specify the concrete C allocator.

## Fast conversion and cleanup

[GraphFast](../theories/Iris/GraphFast.v) instantiates the shared
`FastInput` contract. On the slow path, acquiring the source yields
another owned occurrence of that same identity. The list builder
borrows it and cleanup spends that root, including on failure.
An acquisition error classified as `TypeError` is replaced using
the supplied message. An error from the list builder is preserved
even when it has the same identity as the acquisition error. Error
classification and diagnostic construction are parameters in this
profile. Releasing the iterator defers collection.

[GraphFastTwice](../theories/Iris/GraphFastTwice.v) uses the same
rule for two calls and a release as the generated C client. A second
call on the first result takes the direct path. Both owned occurrences
exist before cleanup and one survives it. The proof invokes all three
logical bindings through [RealizeTemporary](../theories/Iris/RealizeTemporary.v).
The general rule requires evidence that each binding can produce an
actual result. Arbitrary partial-correctness proofs do not imply that
property.

## Checked examples

[Graph examples](../theories/Iris/GraphConvertExample.v) cover direct
copies with a nonempty queue, a sequence of conversions exhausting
the reserve, empty tuple reuse and early versus late errors.
[Collection wrappers](../examples/collections/Convert.v) and the
[repeated fast client](../examples/sequence/FastGraph.v) specialize
the generated C proofs to these profiles. They assume the API
contracts. The native checks in [collections](../examples/collections/check_collections.py)
and [sequence](../examples/sequence/check_sequence.py) also use an
iterator that yields itself twice, checking exact reference counts
after success, release and a late exception.
