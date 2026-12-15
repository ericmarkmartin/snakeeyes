# Automatic thread-state scopes

A C caller can enter Python from a fresh native thread, a thread with a
saved Python state, or an already attached thread. The
[3.13 thread API](https://docs.python.org/3.13/c-api/init.html#c.PyGILState_Ensure)
requires each `PyGILState_Ensure` to have a matching
`PyGILState_Release` on the same thread.

[Runtime/GILState.v](../theories/Runtime/GILState.v) separates an
automatic association from the current attachment. The two can diverge
while the worker has temporarily released the interpreter lock.

| Before entry | `GetThisThreadState` before entry | `Ensure` result | Matching `Release` |
| --- | --- | --- | --- |
| No association | Null | `UNLOCKED` | Clear and retire the new state |
| Saved state | Associated state | `UNLOCKED` | Detach and retain the association |
| Attached state | Associated state | `LOCKED` | Keep the same attachment |

The query returns a borrowed pointer. Knowing its address gives no
permission to use the state while detached. Waiting for the lock can
change the world. The binding supplies the successful wait, allocation
and cleanup relations and must justify automatic-state support and
safe execution throughout the call. This profile uses a designated
interpreter and exclusive lock domain. It excludes mixing automatic
state management with subinterpreters, racing shutdown and fatal
allocation failures.

## Nesting and cleanup

[Iris/GILScopes.v](../theories/Iris/GILScopes.v) reuses the suspended
frame resources of the [exception stack](exception-stack.md). Each
entry issues a separate ticket recording the worker generation, prior
mode and older scopes. The innermost ticket restores exactly its prior
context. Identical enum values from two calls still require two tickets.
[Iris/GILState.v](../theories/Iris/GILState.v) expresses the calls over
an abstract binding and proves balanced and nested executions.

[CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Python/pystate.c#L2810-L2858)
allows destructors to reenter Python while clearing an automatically
created state. [Iris/GILRegistration.v](../theories/Iris/GILRegistration.v)
implements the abstract transition rules on the
[thread scheduler](thread-ownership.md). It keeps the outer ticket
across a cleanup callback and requires that callback to restore the
same attached scope. The scheduler may have changed in the meantime.
A separate rule pair lets a caller temporarily save and restore its
state with any number of open scopes.

`guarded_automatic` proves a complete execution with a reentrant
finalizer and a running guard for the process and interpreter.
`fresh_scope_reentry` instantiates it from an empty scheduler. After
returning, the worker is detached, the lock is available and the retired
registration has no interpreter. These are ghost updates for successful
transitions. A runtime still needs to implement the interleaving,
thread-local storage, object cleanup and locking.

## Checked C clients

[CAPI/GILState.v](../theories/CAPI/GILState.v) specializes the contracts
to the target's unsigned 32-bit enum. The
[generated-body proofs](../examples/gilstate/Proof.v) cover all three
Limited API calls and two [clients](../examples/gilstate/gilstate.c)
that store and return the enum across releases. The nested client
always returns `LOCKED` for the inner call.

The [native checks](../examples/gilstate/check_gilstate.py) use
`ctypes.PyDLL` and `ctypes.CDLL` for attached and detached calls.
A [pthread probe](../examples/gilstate/inspect.c) starts with empty
thread-local storage, installs a capsule in the thread dictionary,
and checks that its destructor can enter and leave the same state
during outer release. The probe also checks the enum encoding used by
the C binding.
