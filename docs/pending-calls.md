# Pending calls

`Py_AddPendingCall` submits a callback to the main thread of the
main interpreter. A producer can be detached. The caller supplies
the [one-shot callback obligation](../theories/Iris/PendingCalls.v),
its payload and a readiness permission for a live submission target.
On queue rejection the caller recovers the obligation and the
payload. The operation preserves the caller's exception indicator.
An accepted request can already have run before the producer sees
the result. A receipt establishes submission only.

## Dispatch order

The [runtime model](../theories/Runtime/PendingCalls.v) follows the
[pinned dispatcher](https://github.com/python/cpython/blob/v3.13.15/Python/ceval_gil.c#L779-L1082).
`Py_MakePendingCalls` requires an attached caller and a clear error
indicator in this profile.

1. Outside the main thread of the main interpreter it returns zero.
2. The main thread checks signals. A signal exception stops the pass,
   including during a recursive call.
3. If the interpreter is already dispatching, the pending queues are
   skipped. Otherwise the dispatcher acquires the handling permission.
4. An internal pass runs first. Its capacity is 300 and the per-pass
   bound is 100. A successful internal pass allows up to 32 public
   callbacks from a queue of capacity 32.
5. An exception terminates the pass. The failing item has been
   removed and the exception propagates. Remaining items can be
   processed by a subsequent pass.

The [scheduler and signal specialization](../theories/Runtime/PendingSignals.v)
uses `attached_thread` and checks both interpreter and worker identity.
It calls the signal scanner directly, as `_PyErr_CheckSignalsTstate`
does. The ordinary [`PyErr_CheckSignals`](signals.md) also checks
for a scheduled collection.

## What the proofs establish

The FIFO proof relates the initial queue, callback trace, appended
items and remaining queue. An item is removed before the callback
executes. A callback may submit another item while the queue mutex is
released. The [Iris storage rules](../theories/Iris/PendingStorage.v)
prove the payload transfer, the exclusion of a second handler and
the ability to enqueue while handling. Queue snapshots are local to
the dispatch decision. A concrete runtime must connect them to the
shared queue and account for concurrent producers and scheduling.
The contracts supply no bound on how soon an accepted call runs.

The [C binding](../theories/CAPI/PendingCalls.v) distinguishes two
uses of `-1`. An enqueue rejection leaves the indicator unchanged,
while a failed dispatch propagates an exception. The
[clients](../examples/pending_calls/Proof.v) include a lock callback
with synchronous release on rejection. The submit-and-dispatch
client returns `1` on rejection, `-1` on dispatch error and `0`
on a successful pass. That pass may skip the submitted callback.

The [native tests](../examples/pending_calls/inspect.c) exercise a
full public queue, FIFO order, recursive dispatch, a requeued item
past the budget, an exception with work remaining, and a call from
another worker. The inspection routines hold the GIL so the tests
can observe the queue between C calls.
