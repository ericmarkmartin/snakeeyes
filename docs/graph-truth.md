# Truth and length on the same receiver

[GraphTruth](../theories/Runtime/GraphTruth.v) interprets
`PyObject_IsTrue` and `PyObject_Not` over the
[sequence graph](graph-size.md). A completed truth call either
produces a Boolean or raises. The C binding converts a returned
Boolean to zero or one, inverting it for `PyObject_Not`. An exception
produces −1 in both cases. The graph and the pending exception come
from the selected service.

## Selection order

The [CPython entry points](https://github.com/python/cpython/blob/v3.13.15/Objects/object.c#L1890-L1931)
give priority to the effective numeric Boolean slot. In its absence,
truth prefers mapping length. Object size prefers sequence length.
A callback that raises ends the call.

| Available behavior | Truth test | Object size |
| --- | --- | --- |
| Exact list or tuple | Stored count is nonzero | Stored count |
| Both length slots | Mapping length is nonzero | Sequence length |
| Only sequence length | Sequence length is nonzero | Sequence length |
| Boolean and length slots | Boolean result | Preferred length |
| No slots on an ordinary object | True | Type error |

The caller supplies an identity classifier for the fast answers of
`True`, `False` and `None` outside the exact list and tuple families.
Other Boolean methods include any required conversion of their results.
The contracts assume well-behaved C slots that use −1 for errors.
They exclude malformed return codes and missing exception indicators.

[StoredTruth](../theories/Iris/StoredTruth.v) reads the effective route
from the current world. It forwards one receiver loan to one handler
and converts a length only on success. [The graph implementation](../theories/Iris/GraphTruth.v)
can use its existing sequence and mapping size services for each length
branch. These services resolve their own slots before any callback runs.
The choice is pure and both lookups see the same world.

## A Boolean method can mutate and return false

[AppendTruth](../theories/Runtime/AppendTruth.v) models two installations
on a list subclass. Both have the [self-appending sequence length](append-length.md)
and the inherited list mapping length. The `TruthBox` installation
adds an `nb_bool` method that directly returns the status from
`PyList_Append(self, self)`.

| Call on a fresh one-item list | `AppendBox` | `TruthBox` |
| --- | --- | --- |
| `PyObject_IsTrue` | 1, one item | 0, two items |
| `PyObject_Not` | 0, one item | 1, two items |
| `PyObject_Size` | 7, two items | 7, two items |
| `PyMapping_Size` | 1, one item | 1, one item |

[The Iris implementation](../theories/Iris/AppendTruth.v) uses the
same single borrowed root for both arguments of `PyList_Append`.
[Checked executions](../theories/Iris/AppendTruthExample.v) cover
predicate, mapping, sequence-only, singleton and default paths. They
include a capacity failure in the four-slot profile. The sequence-only
case is an independent installation used to test fallback.

[The Caesium clients](../examples/truth/GraphTruth.v) prove the two
generated wrappers. For the Boolean override they use the generated
C callback itself, assuming dispatcher forwarding to that target and
the nested self-append contract. The logical implementation and these
client proofs share the same relational effects.
[Native truth tests](../examples/truth/check_truth.py) check mutation,
reference counts and exception identity through both wrappers.
[The length tests](../examples/length/check_length.py) exercise the
actual `AppendBox` and `TruthBox` fixtures.
