# Attaching and detaching Python thread states

[Runtime/ThreadAPI.v](../theories/Runtime/ThreadAPI.v) gives API calls a
view of the [scheduler](thread-ownership.md) and the rest of the runtime.
A usable state belongs to a particular worker generation and interpreter.
The binding determines which registered states have usable fields. This
allows a cleared state to remain registered until deletion.

| Operation | Requires | Returns to the caller |
| --- | --- | --- |
| `PyEval_SaveThread` | Attached state | State address and saved-state resource |
| `PyEval_ReleaseThread(t)` | State `t` attached | Saved-state resource |
| `PyEval_RestoreThread(t)`, `PyEval_AcquireThread(t)` | Detached worker and saved `t` | Runtime with `t` attached |
| `PyThreadState_Swap(next)` | Known current state or detached worker, plus any distinct replacement | Previous state address or null, and any displaced saved state |

A call that can block needs protection from finalization throughout the
interval. The binding accounts for this in the runtime resource. The
running guard in [ThreadIdentity](../theories/Iris/ThreadIdentity.v)
is one implementation. The contracts describe successful attachment
and make no progress guarantee.

## What survives the gap

[Iris/ThreadAPI.v](../theories/Iris/ThreadAPI.v) uses a separate
`saved t i` resource for the detached state. It can carry local exception
roots and handler control as in
[ThreadExecution](../theories/Iris/ThreadExecution.v). Another thread can
run in the interim, so a successful return establishes the same attached
state and interpreter on a potentially different heap.

In [CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Python/pystate.c#L2440-L2459)
even swapping a thread state for itself detaches and reattaches it.
`self_swap` characterizes this operation as a round trip. `swap_projects`
proves that each successful swap has an underlying scheduler transition.
The Iris rules distinguish a self-swap, which needs no extra saved
state, from replacing the running state with a different one.

## Queries and the C binding

[CAPI/ThreadAPI.v](../theories/CAPI/ThreadAPI.v) covers
`PyThreadState_Get` and `PyInterpreterState_Get` when the worker is
attached. The getters for the owning interpreter and IDs require a
known usable thread state in the current interpreter. The
`PyInterpreterState_GetID` contract covers its non-null success path.
Thread-state IDs are unsigned 64-bit values, interpreter IDs are signed
64-bit values and native thread IDs are a separate concept.
The deprecated `PyEval_InitThreads` is a no-op on this target.
The 3.13 manifest lists `PyEval_ThreadsInitialized` and
`PyThreadState_DeleteCurrent` as ABI-only.

The [C clients](../examples/thread_api/thread_api.c) include the actual
`Py_BEGIN_ALLOW_THREADS` and `Py_END_ALLOW_THREADS` macros.
[Their proofs](../examples/thread_api/Proof.v) check the generated local
pointer store, restoration and final current-state query. A second
client composes the thread-state and ID getters. The
[native probe](../examples/thread_api/inspect.c) also suspends a worker
with a pending exception, lets a fresh pthread enter Python, then
checks that the original worker resumes with the same exception.
