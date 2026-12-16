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

## Checked CPython queries

[ThreadQueryClients.v](../implementations/cpython/ThreadQueryClients.v)
links the generated `client_thread`, `client_interpreter`, `client_owner`,
`client_thread_id`, `client_interpreter_id` and `client_current_id` to
the CPython 3.13.15 bodies. [The binding](../implementations/cpython/ThreadQuery.v)
asks the scheduler representation to lend the current worker's TLS
cell while attached, and the relevant fields for a usable state.
It restores each loan before returning. These conditions leave the
implementation of attachment, locking and finalization open.

* [ThreadGet.v](../implementations/cpython/ThreadGet.v) follows the TLS
  load in `current_fast_get`. The unchecked getter can return null.
  A live thread-state address justifies the checked getter's guard.
* [ThreadInterpreter.v](../implementations/cpython/ThreadInterpreter.v)
  follows the same guard, reads the interpreter from the thread state
  and rules out the second fatal branch with the interpreter's bounds.
* [ThreadInfo.v](../implementations/cpython/ThreadInfo.v) reads the
  owner, the unsigned thread-state ID and the signed interpreter ID.
  The combined `wp_current_id_fields` proof starts with just the TLS
  and ID cells plus loaded function entries.

The generator checks signatures, TLS storage class, field offsets
and C types. It gives each implicit `__func__` array and error literal
a named address. The projected TLS cell belongs to one worker for
the duration of a query.

[ThreadDiagnostic.v](../implementations/cpython/ThreadDiagnostic.v)
separately verifies the defensive `PyInterpreterState_GetID(NULL)`
branch. It loads `PyExc_RuntimeError`, passes the literal
`no interpreter provided` to the translated string setter and returns
`-1`. The proof retains the actual pending exception because decoding
or installing the message can fail. The native probe checks the ordinary
`RuntimeError` outcome. Portable clients use the known-interpreter rule.
