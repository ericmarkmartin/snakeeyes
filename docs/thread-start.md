# Starting and stopping native workers

`PyThread_start_new_thread` accepts a C callback and a payload.
The [3.13 pthread implementation](https://github.com/python/cpython/blob/v3.13.15/Python/thread_pthread.h#L226-L349)
copies both into a temporary allocation. A failed start returns
`ULONG_MAX`. A successful start detaches the pthread and returns its
numeric identifier. The child can run before the starter returns.

The [runtime relation](../theories/Runtime/ThreadStart.v) registers a
new [worker generation](thread-ownership.md) detached from Python.
It proves that the starter and child differ, that a fresh child starts
without a Python thread state, and that the starter can still be
active after the child's exit. A receipt records a historical event.
It grants no current worker ticket or join permission.

## Callback transfer

The [Iris contract](../theories/Iris/ThreadStart.v) takes the
one-shot callback obligation and an arbitrary payload. The host
provides a readiness permission covering the caller, initialization
and safe runtime lifetime during submission. The host must also
justify its actual thread identifiers and the detached worker's
identity. The standard identifier observation is `launch_ident`,
using the same pthread value as
[`PyThread_get_thread_ident`](native-threads.md).

On failure the caller recovers both the callback obligation and
payload. On success the scheduler owns the job. The
[dispatch proof](../theories/Iris/ThreadDispatch.v) combines the
callback with an exclusive worker ticket, handles recycled native
identifiers, and issues a persistent receipt. A second copy of a
pending job contradicts ticket exclusivity. Normal return delivers
the callback postcondition to the host.

The [C clients](../examples/thread_start/Proof.v) use a
[lock release token](thread-locks.md) and protected data as the
payload. On success the callback releases the lock and gives its
restored share to the host. A separate synchronization protocol would
be needed to recover that share in the starter. On failure
`client_transfer_or_release` releases the lock itself and recovers
the share. This last client requires `ReservedFailure`, which
excludes successful IDs equal to `ULONG_MAX`. The more general
`MayAliasFailure` profile leaves the collision possible.

## Host assumptions

Caesium models a fixed initial collection of threads. Its language has
no dynamic fork operation. The [C binding](../theories/CAPI/ThreadStart.v)
therefore assumes a host capable of submitting jobs. The proof
establishes the logical resources for dispatch, leaving actual worker
creation, scheduling, and progress to a host implementation.

[`PyThread_exit_thread`](https://github.com/python/cpython/blob/v3.13.15/Include/pythread.h#L20-L39)
requires a detached worker and an explicit safe-unwind permission.
That permission covers initialized pthread support, a full C stack
that permits termination, and safe disposal of outstanding stack
references and cleanup duties. The
[uninitialized branch](https://github.com/python/cpython/blob/v3.13.15/Python/thread_pthread.h#L417-L431)
can exit the process and is outside this profile.

A weakest precondition with postcondition `False` excludes normal
return under partial correctness. It permits divergence. Actual
worker retirement requires a separate host stop event and the
`retire_dispatched` update. The [native tests](../examples/thread_start/inspect.c)
check the returned ID and lock transfer. A dedicated joinable pthread
with a C-only call chain exercises the non-returning exit path.
