# Native lock permissions

An allocated lock can protect an arbitrary Iris proposition `P`. A
client with a fractional share may try to acquire the lock. Success
transfers `P` and a release token to the client. The lock keeps that
client's share until release. Failure and interruption return the
unchanged share. Release takes the token and `P`, and gives back the
exact share used at acquisition. A different worker can release a
lock if it receives both resources.

[LockStorage.v](../theories/Iris/LockStorage.v) proves these steps
with ghost variables for lifetime and occupancy. Combining all shares
rules out a held lock and outstanding waiters following this protocol.
Destruction requires that full share and returns `P`. A stale share
contradicts the destroyed state. The `handoff` proof runs through a
busy poll and successive acquisitions by two clients. These rules
supply the logical updates a runtime proof would use at the lock's
decision point. They leave the implementation's synchronization
invariant and its connection to a particular lock address open.

## Requests and assumptions

The [runtime relation](../theories/Runtime/ThreadLocks.v) separates
the decision point from any earlier interference. On the pinned
[pthread semaphore backend](https://github.com/python/cpython/blob/v3.13.15/Python/thread_pthread.h#L453-L626)
a negative timeout waits indefinitely, zero polls, and positive
microseconds convert to nanoseconds with saturation at `2^63 - 1`.
The [contracts](../theories/Iris/ThreadLocks.v) permit interruption
only when requested. A plain acquire never requests interruption.
`NormalOperation` assumes working platform primitives, so a returning
blocking plain acquire succeeds. `AllowAbnormalFailure` additionally
permits an unsuccessful acquire on platform failure. Both profiles
assume successful release and destruction of valid locks. Neither
provides a fairness guarantee or a deadline proof.

The [C binding](../theories/CAPI/ThreadLocks.v) follows the
[3.13 header](https://github.com/python/cpython/blob/v3.13.15/Include/pythread.h#L48-L83).
The timed result uses the target's unsigned enumeration type. The plain
result uses a signed integer and release returns void. The
[client proofs](../examples/thread_locks/Proof.v) include the two
branches of a try-and-release and a temporary allocation that recovers
`P` on both paths. The [native tests](../examples/thread_locks/check_thread_locks.py)
release the GIL around calls, exercise a timeout and transfer a release
to another worker.
