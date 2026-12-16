# Length dispatch in the sequence graph

[GraphSize](../theories/Runtime/GraphSize.v) gives a single interpretation
of the size APIs over the graph used by [signed indexing](graph-signed.md).
The current payload, effective methods and exception state can all change
between calls.

| API | Exact list or tuple | Other receiver |
| --- | --- | --- |
| `PyObject_Size` and `PyObject_Length` | Count stored entries | Prefer the sequence slot, then the mapping slot |
| `PySequence_Size` and `PySequence_Length` | Count stored entries | Use the sequence slot |
| `PyMapping_Size` and `PyMapping_Length` | Count stored entries | Use the mapping slot |
| `PyList_Size` and `PyTuple_Size` | Count stored entries | Require a readable row of the matching family, including on subclasses |

The order follows the [object](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L54-L80),
[sequence](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L1724-L1753)
and [mapping](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L2309-L2339)
entry points. Each alias has its own generated C client. The
[list](https://github.com/python/cpython/blob/v3.13.15/Objects/listobject.c#L339-L348)
and [tuple](https://github.com/python/cpython/blob/v3.13.15/Objects/tupleobject.c#L88-L96)
getters use the direct payload view. Their typed contracts require a
matching row with a count representable in `Py_ssize_t`.

## One selection per call

[StoredDispatch](../theories/Iris/StoredDispatch.v) reads the current
state and selects one handler. The callback gets the receiver loan
and the state. If the selected sequence method raises, the dispatcher
propagates its exception and any mutations. Mapping is a fallback
only when the sequence method is absent.

[The Iris implementation](../theories/Iris/GraphSize.v) discharges
the language-independent size contracts from separate sequence and
mapping services. The direct getters and exact built-in cases use the
stored row. The same sequence service can adjust negative indices in
`PySequence_GetItem`, `PySequence_SetItem` and `PySequence_DelItem`.
The missing-slot case installs a pre-existing type error in this
profile. No claim is made about concrete diagnostic text or allocation
of fresh exception objects.

## A callback can change the next result

[GraphSizeExample](../theories/Iris/GraphSizeExample.v) runs a list
subclass with a reversing length method. The initial graph contains the
row `[5, 5, 4]`. A direct count leaves it unchanged. Any of the six
protocol calls produces `[4, 5, 5]`. The new count is still three, but a
subsequent `PyList_GetItem(receiver, 2)` borrows 5. At an artificial
bound of two the same method mutates the row and then raises.
The direct read is skipped. These executions use separate evidence
that each logical service can produce a result.

[The generated C clients](../examples/length/GraphSize.v) assume the
size and item APIs satisfy these contracts. The results include the
post-call world, the exact exception indicator and the caller's loan.
A borrowed item is valid in the returned world. Keeping it through
another mutation requires independent lifetime evidence. The proofs
use a live receiver and an initially clear exception indicator.
[Native regressions](../examples/length/check_length.py) exercise the
same dispatch choices on CPython.
