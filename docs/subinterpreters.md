# Visiting a subinterpreter

The [limited API client](../examples/subinterpreters/subinterpreters.c)
saves the identity of its current thread state, calls `Py_NewInterpreter`,
ends the child, explicitly restores the original state and queries it
again. The [Caesium proof](../examples/subinterpreters/Proof.v) proves that
the returned pointer identifies the original state and that the visit
produced the retirement resources for the child.

## Creation

[CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Python/pylifecycle.c#L2282-L2417)
disables the automatic GIL-state check and issues the
`cpython.PyInterpreterState_New` audit event in the original state.
The [creation relation](../theories/Runtime/Subinterpreters.v) reuses
[raw interpreter allocation](state-lifecycle.md), detaches the parent,
configures and registers a child state, attaches it and initializes
the Python environment. The child uses the main interpreter's lock
domain. Initialization may reenter Python.

The legacy constructor invokes `Py_ExitStatusException` on a failed
status in this release. The profile requires an active parent,
successful creation and safe initialization. It covers normal return
with a current child and a suspended parent. It excludes automatic
`PyGILState_*` management across interpreters and makes no claim of
extension-module isolation.

## Shutdown

`Py_EndInterpreter` requires a current child with no active frames and
a safe shutdown. The [shared shutdown prefix](../theories/Runtime/InterpreterShutdown.v)
marks the interpreter as shutting down, waits for threads, finishes
pending calls and invokes exit handlers. The
[implementation](https://github.com/python/cpython/blob/v3.13.15/Python/pylifecycle.c#L2432-L2469)
checks that only the current thread state remains **after** those
callbacks. The general relation permits other states at entry. The
example uses a narrower profile with a single state at entry and an
explicit guarantee that shutdown preserves the selected parent.

Clearing handles the audit event and its possible failure.
[Deletion](https://github.com/python/cpython/blob/v3.13.15/Python/pystate.c#L934-L990)
leaves no state attached to this worker. The
[Iris contracts](../theories/Iris/Subinterpreters.v) keep the parent's
saved registration separate from the child's shutdown permission.
The [thread API](thread-api.md) consumes that registration when
`PyEval_RestoreThread` reacquires the parent's lock.

## Resources and checks

[ThreadBootstrap](../theories/Iris/ThreadBootstrap.v) establishes a
fresh scheduler and registry from a supplied initialized interpreter.
[SubinterpreterStorage](../theories/Iris/SubinterpreterStorage.v)
gives one realization of the ownership transfers. It permits the
shutdown continuation to change both scheduler and registry while the
child's exclusive phase fragment remains protected. The continuation
must return the last child registration and the resources needed to
dispose of the interpreter.

`visit_from_main` proves a complete sequence of ghost updates for one
worker and a shared lock. The parent resumes and the two retired child
identities remain recorded. This example assumes initialized fields
and cleanup obligations supplied by the implementation. It proves no
particular native allocation or destructor body.

The [native check](../examples/subinterpreters/check_subinterpreters.py)
performs two visits in a single-threaded process. It checks both parent
pointers and observes the two creation audit events with empty arguments.
The forwarding wrappers are verified in Rocq. Only the complete round
trip returns directly to the Python test harness.
