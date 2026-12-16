# Signed indexing in the sequence graph

[GraphSigned](../theories/Runtime/GraphSigned.v) instantiates the existing
sequence API semantics over the same published rows, roots, exception
indicator and iterator queue as [direct list operations](graph-list.md).
A direct slot requires an exact class match. Knowing that a subclass
has a list payload gives access to its stored elements through the list
API, but its sequence methods can run arbitrary code.

| API | Exact list | Exact tuple |
| --- | --- | --- |
| `PySequence_GetItem` | Promote one stored occurrence | Promote one stored occurrence |
| `PySequence_SetItem` | Copy the assignment value into one slot and release its former value | Reject before measuring |
| `PySequence_DelItem` | Shift the tail and release the removed occurrence | Reject before measuring |

These rules follow [the signed entry points](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L1875-L1995)
and [the list assignment slot](https://github.com/python/cpython/blob/v3.13.15/Objects/listobject.c#L1087-L1119).
The safe profile assumes live receiver handles, a non-null assignment
value for the setter, an initially clear indicator and an available
item implementation whenever the selected route invokes it.

## Length and callback order

[The dispatcher](../theories/Iris/RealizeIndex.v) checks for an item
slot before testing the index. For a negative index and an available
length slot, it calls that slot once. On failure it skips the item
method and preserves both the exception and the modified world.
On success it adds the measured length once. The resulting index may
still be negative. Nonnegative indices bypass the length service.

[The graph implementations](../theories/Iris/GraphSigned.v) select the
item method in the world left by measurement. A client can install
[callback contracts](../theories/Iris/GraphRoutes.v) for other classes.
A fallback can replace Python methods, mutate rows or raise. When
relating this model to a concrete slot table, the implementation must
justify the selected call through the table that the C entry point
retains across measurement. The model makes no claim about arbitrary
rewrites to C function pointers during a call.

The [direct slot](../theories/Iris/GraphSlot.v) reuses a one-element
[splice](list-splice.md) for successful assignment and deletion. It
publishes the edited list and temporarily roots the displaced value
before invoking cleanup, which may reenter. Deleting one item needs
no resize request. A miss installs the configured index exception
without releasing a value. The caller retains the setter's input on
both exits. This differs from the stealing `PyList_SetItem` API.

## A list subclass that mutates during measurement

[SignedScript](../theories/Runtime/SignedScript.v) describes a subclass
whose length method reverses the stored list. Its methods use the
supplied integer directly, raising on a negative index. Its other
fallback receivers report an unsupported operation. The script models
method behavior directly and assumes its internal operations succeed
except for the specified index and length errors.

[SequenceBootstrap](../theories/Iris/SequenceBootstrap.v) initializes
a store from an arbitrary closed graph of published sequence rows.
Each row gets the matching object record and payload permission. It
preserves the permissions for all unrelated objects and checks both
queue lists before acquiring their roots.

[The logical example](../theories/Iris/GraphSignedExample.v) starts
with a checked class edge from class 11 to the list class and a list
containing two occurrences of object 5. Its handlers implement the
[callback contracts](../theories/Iris/SignedScript.v) and defer
collection. The table shows object identities.

| Call | Index sent to method | Stored values on return | Result |
| --- | --- | --- | --- |
| Get at −1 | 2 | 4, 5, 5 | New root for 5 |
| Set at −2 to 4 | 1 | 5, 4, 4 | Success |
| Delete at −3 | 0 | 4, 5 | Success |
| Set at −3 to 4 | −1 | 5, 4 | Index exception |

The acquired root survives all three subsequent calls. A separate
small-bound example makes measurement fail after the reversal. The
[execution rules](../theories/Iris/SignedExecution.v) require evidence
that each chosen logical service produces a result. The public
partial-correctness contracts do not require termination.

[The generated wrapper proofs](../examples/indexed/Signed.v) derive
the four corresponding C postconditions at the real signed-size bound.
They assume the API implements the sequence model. The
[native tests](../examples/indexed/check_indexed.py) also check overflow
after mutation, release after deletion and an immutable tuple subtype
whose length method must never be called.
