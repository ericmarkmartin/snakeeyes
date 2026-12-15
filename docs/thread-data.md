# Thread and interpreter data

The [C clients](../examples/thread_data/thread_data.c) exercise three
state getters on the [thread API](thread-api.md).

| Getter | On success | When absent |
| --- | --- | --- |
| `PyThreadState_GetDict()` | Borrow from the current thread | Null, including while detached |
| `PyInterpreterState_GetDict(interp)` | Borrow from the known interpreter | Null |
| `PyThreadState_GetFrame(t)` | Own a reference to the executing frame | Null |

## Allocation and ownership

[Runtime/ThreadData.v](../theories/Runtime/ThreadData.v) models a
dictionary slot in a thread or interpreter. Existing slots preserve
identity and the world. The first access to an empty slot can allocate
and install an empty dictionary. Allocation failure clears its error
and returns null. `get_again` proves that immediate repetition after a
successful lookup returns the same dictionary.

[The Iris contracts](../theories/Iris/ThreadData.v) tie borrowed results
to the world after installation. The [C specialization](../theories/CAPI/ThreadData.v)
uses that fact to verify a call to `Py_XNewRef` before the thread exits.
A non-null result then carries a separate strong reference.

For frames the model reuses
[FrameScopes.get_frame](../theories/Runtime/FrameScopes.v), including
the branch that quietly handles allocation failure. A binding supplies
the activation view for each known live thread state. The
[3.13.15 implementation](https://github.com/python/cpython/blob/v3.13.15/Python/pystate.c#L1958-L2011)
returns a strong reference for the thread-state getter. The
[proofs](../examples/thread_data/Proof.v) include reading the current
thread and using its address in that getter.

[Native checks](../examples/thread_data/check_thread_data.py) measure
reference-count changes across both paths. A [worker probe](../examples/thread_data/inspect.c)
observes an empty frame stack and a distinct thread dictionary while
sharing the interpreter dictionary. It keeps its own dictionary alive
across retirement of the worker's automatic thread state.
