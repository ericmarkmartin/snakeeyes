# Executing context managers on the object graph

The [context manager contracts](context-managers.md) allow arbitrary
descriptors, callbacks and cleanup. [ManagerGraph.v](../theories/Iris/ManagerGraph.v)
constructs one implementation of those contracts entirely in Iris.
`execute_script_manager` consumes a root to a manager with a clear
pending indicator. Its result contains a relational execution witness,
the resulting graph, the original handler stack and the pending indicator
for the outcome.

## What the implementation does

[ManagerProfile.v](../theories/Runtime/ManagerProfile.v) supplies an effective
class search order. A designated function class triggers binding. The
lookup allocates a fresh logical object with strong edges to the function
and receiver. A direct callable instead receives a new root. Failure sets
the pending indicator to a reserved error. The profile leaves the concrete
representation of the wrapper open.

[ManagerScript.v](../theories/Runtime/ManagerScript.v) describes callbacks
whose replies are drawn from a rooted pool. The body changes an owner's
`__exit__` attribute before returning or raising. The call through the saved
wrapper decodes the original function and receiver from its edges.
[ManagerRun.v](../theories/Runtime/ManagerRun.v) gives an executable evaluator.
`manager_run_exact` proves both directions of its correspondence with
`with_context` for this profile, including the resulting graph.

On exceptional exit, [ContextFrames.v](../theories/Iris/ContextFrames.v)
moves the pending exception into an active handler.
[ContextHooks.v](../theories/Iris/ContextHooks.v) passes the decoded
arguments to the callback. The caller keeps the suspended frame ticket.
Both `__exit__` and the truth conversion start with the original exception
visible and the pending indicator clear. Restoration consumes the ticket,
recovers the enclosing handler, and either clears the indicator, propagates
the original exception or installs the replacement. A normal exit discards
the returned object without testing it.

## Checked example

[ManagerCases.v](../theories/Runtime/ManagerCases.v) defines ten scenarios.
A protocol error has its own identity, distinct from all expected errors.
In every case the instance has a shadowing `__exit__` field. Whenever
the body starts it installs this shadow on the class too. The callback
checks the target, receiver and arguments.

| Scenario | Outcome | Class exit after the operation |
| --- | --- | --- |
| Missing enter | Missing method error | Original |
| Missing exit | Missing method error | Absent |
| Enter raises | Enter error | Original |
| Normal exit | Completed | Replacement |
| Exit raises on the normal path | Exit error | Replacement |
| Truthy result on the exceptional path | Suppressed | Replacement |
| Falsy result on the exceptional path | Body error | Replacement |
| Exit raises during handling | Exit error | Replacement |
| Truth conversion raises | Conversion error | Replacement |
| Direct exit callable without an implicit receiver | Suppressed | Replacement |

[CheckGraph.v](../theories/Runtime/CheckGraph.v) proves a finite checker
equivalent to heap closure and verifies the initial root list.
[ManagerSetup.v](../theories/Iris/ManagerSetup.v) allocates the graph
and starts an enclosing handler. The [Iris cases](../theories/Iris/ManagerCases.v)
run the operation and recover the enclosing handler's original reference.
When the body raises the same exception and the exit result is false,
`unsuppressed_outer_alias` proves at least three independent roots to that
identity. One came from the outer handler, one belongs to the pending
indicator and one stays in the callback pool.

This profile uses logical allocation with deferred collection, total
callback scripts, unit-valued bodies and no traceback object. It omits
exception chaining and immediate finalizer effects. Realizability means
the Iris operations can be performed as logical updates. Linking them
to a production interpreter still requires a proof about its code and
representation.
