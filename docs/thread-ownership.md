# Thread states, interpreters and lock handoff

The [thread-state API](https://docs.python.org/3.13/c-api/init.html#thread-state-and-the-global-interpreter-lock)
lets a worker detach from Python while it does other work. The model
separates the native worker, its registered Python thread states, each
state's interpreter and the interpreter's lock domain. Several
interpreters can share a domain. Each can instead use its own domain.

## What a registration proves

[ThreadIdentity](../theories/Runtime/ThreadIdentity.v) pairs a native
number with a generation. Exiting ends the generation. A later worker
with the same number gets a larger generation. This is a proof discipline
for thread-affine clients. It makes no assumption that CPython detects
reused IDs. A runtime that supports moving a detached state can supply
a separate transfer permission for `move_registration`. Rebinding changes
the owner and preserves the interpreter.

[Threads](../theories/Runtime/Threads.v) tracks workers, state registrations
and the current owner of each lock. Each attached worker has a registered
state and owns its interpreter's lock. Every occupied lock has a
corresponding attached worker. `attach_coherent` and `detach_coherent`
preserve both directions. Unused registrations can coexist with an
attachment on the same worker.

[ThreadSwitch](../theories/Runtime/ThreadSwitch.v) separates an invalid
worker query from a valid query returning a null current state.

| `current_thread schedule worker` | Meaning |
| --- | --- |
| `Some (Some t)` | State `t` is attached to this worker |
| `Some None` | This worker is registered and detached |
| `None` | The worker is unknown, exited or from an obsolete generation |

A [swap in CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Python/pystate.c#L2440-L2459)
can release one lock before acquiring another. `swap_thread` therefore
allows an intervening schedule change. The binding describes that gap
and the acquisition conditions. These rules describe successful steps
and make no progress or fairness guarantee.

## What Iris keeps across a handoff

[Iris/Threads.v](../theories/Iris/Threads.v) uses separate exclusive
tickets for the worker, registration and domain. A running thread holds
all three. Two simultaneous `running_ticket` resources require different
native workers, state IDs and domains.
[Iris/ThreadRegistry.v](../theories/Iris/ThreadRegistry.v) implements
registration, worker reuse and transfer. The `saved_state_after_reuse`
proof shows that after reuse the old saved state needs explicit rebinding
before it can authorize any attachment. Retiring a registration records
a permanent tombstone. The binding is responsible for prior cleanup.

[ThreadExecution](../theories/Iris/ThreadExecution.v) splits the
[exception stack](exception-stack.md) into shared and thread-local
resources. A detached state keeps its pending and handled exception
roots and its handler control. It gives up the shared heap authority
and lock. `restore_after_interference` lets another computation use that
authority and returns the saved thread on the resulting heap.

[ThreadHandoff](../theories/Iris/ThreadHandoff.v) checks two executions.

* In `exchange_interpreter`, thread 10 suspends with one exception both
  pending and handled. Thread 20 acquires the same lock, allocates an
  object and detaches. Thread 10 resumes with both exception roots and
  the new object visible.
* In `independent_interpreters`, two threads execute simultaneously
  under separate domains. Both heaps use logical object number zero
  and their heap authorities are provably distinct.

## Finalization and scope

A blocking call that requires the runtime to stay outside finalization
needs evidence for the entire interval. [Iris/ThreadIdentity.v](../theories/Iris/ThreadIdentity.v)
supplies a fractional `running_guard` covering both process and
interpreter. While a client holds a share, the corresponding shutdown
transition cannot recover all its required permissions. A binding using
this protocol must account for those shares when it initiates shutdown.
A one-time status observation cannot establish that guarantee.

This profile covers exclusive lock domains. A free-threaded runtime
would need its own access protocol for shared objects. These proofs
leave native blocking, shutdown behavior without the guard, machine
representations, worker registration policy and callback cleanup to
the implementation.
