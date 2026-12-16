# Palladium calls into generated C

A field lookup can remove a descriptor from its class, pass that
descriptor to C, and still return it to the Python caller. What if
the caller immediately uses the result as a second field name?
The second lookup can raise while the first result stays live.

Start with [`compiled_query_verified`](../examples/c_functions/HookSequence.v).
The proof uses one operational machine for both calls, including the
generated body of [`client_echo`](../examples/c_functions/c_functions.c).
Its abstract contract says that the caller recovers its argument and
receives a new owned reference to that same identity. The implementation
calls `Py_IncRef` before returning the pointer.

## Two lookups, one native history

The first operation calls a dynamic attribute reader on receiver 2.
On success the client keeps the object and passes it back as the
second name. A first-call exception skips the second call.
[HookFollow.v](../theories/Palladium/HookFollow.v) gives the exact
public result. In the table, numbers are object identities in the
[example heap](../theories/Palladium/HookStackGraph.v).
The increment import logs the retained identity, most recent first.

| First input and path | Saved result | Last outcome | Added to the log |
| --- | --- | --- | --- |
| Field 6, getter succeeds | Descriptor 14 | Raised 31 | 14 |
| Field 6, getter raises and the fallback handles it | Name 6 | Returned 13 | 6 |
| Field 6, getter raises and the exception passes through | None | Raised 7 | Nothing |
| Absent name 12 | Name 12 | Raised 15 | 12 |
| Receiver 2 as an invalid name | None | Raised 31 | Nothing |

In the first row, the getter removes its own class entry before Echo
retains the descriptor. Using that object as a name raises. The final
roots include the pending exception *and* the saved descriptor.
[HookFollowSafety.v](../theories/Palladium/HookFollowSafety.v) checks
the effect of a sweep with those roots. No class edge is needed to keep
14 alive. Here “None” in the saved-result column means no saved root.

[HookClients.v](../examples/c_functions/HookClients.v) uses only the
public contract of the reader, hiding its private state. For the
implementation proof, [HookCallbacks.v](../examples/c_functions/HookCallbacks.v)
links the Python frames, descriptor and fallback services and generated C.
[HookHistory.v](../examples/c_functions/HookHistory.v) identifies the
individual paths, and [HookVerification.v](../examples/c_functions/HookVerification.v)
checks one invocation. [HookPhases.v](../examples/c_functions/HookPhases.v)
and [HookSequence.v](../examples/c_functions/HookSequence.v) carry the
actual native state across the second invocation. The final log
contains exactly the saved identity when present. If the first
lookup raised, even the native allocation history is unchanged.

## What crosses the boundary

The [shared stack](interop.md#the-shared-stack) maintains one sequence of
suspended Python frames and native calls. In these examples Echo and
Relay use their generated [C function bodies](../examples/c_functions/c_functions.c).
Relay calls `PyObject_CallNoArgs` on its argument and passes back the
result or pending exception. [CallbackBridge.v](../examples/c_functions/CallbackBridge.v)
treats that API and `Py_IncRef` as imports. The former dispatches an
actual nested call on the stack. The latter transfers a reference
and can record it in private state. The log observes that import,
so it does not count every logical root or read a CPython refcount.

To reuse the proof with a new Python host, establish three properties.

1. Show how to extend the host with private data and project its
   steps back to the public state. [ServiceCallbacks.v](../examples/c_functions/ServiceCallbacks.v)
   gives `project_service_calls` for complete executions. The public
   world includes the mutations made during callbacks.
2. Link each host entry against the recursive calling contract.
   [ServiceLink.v](../examples/c_functions/ServiceLink.v) supplies the
   generated methods, imports and fallback. The ownership proof keeps
   argument loans, result roots and pending exceptions separate.
3. For a witness of completion, prove a bound on simultaneously
   active C methods and supply enough space. Use
   [CallbackBounds.v](../examples/c_functions/CallbackBounds.v) for
   nested calls, [SequenceBounds.v](../examples/c_functions/SequenceBounds.v)
   for consecutive calls and [TraceBounds.v](../examples/c_functions/TraceBounds.v)
   for effect summaries. `realize_service_calls` constructs a matching
   generated execution under its space premise.

The concrete examples start with the [linked table and empty C heap](../examples/c_functions/MixedPrograms.v).
Iris adequacy rules out stuck states and constrains every completion.
A witness establishes that one run completes. Stack allocation can
still diverge. [Native history preservation](interop.md#repeated-crossings-of-the-language-boundary)
keeps the table, heap bytes and existing allocation records intact
while allowing new records for freed slots.

## Returning from a manager

The [saved-exit example](palladium.md#replacing-the-exit-in-a-getter)
also uses Echo. A successful body returns the manager object through
Echo. The saved Python method can then call Echo on `None` or on the
body's exception. Both calls execute in the same world. When a call
is rejected the corresponding fallback raises the error for the
currently visible handler.

[ManagerCallbacks.v](../examples/c_functions/ManagerCallbacks.v)
installs the generated C methods and lowers the Python frames to
temporaries. `compiled_manager_project` relates whole completed
activations to the same public `with_context` relation as the abstract
example. [ManagerClient.v](../examples/c_functions/ManagerClient.v)
gives an Iris proof of that contract for this actual binding.
`checked_manager_client` hides the concrete memory and recorded
increments. The handler resources, output ownership and final public
world remain available for further client reasoning.

[ManagerVerification.v](../examples/c_functions/ManagerVerification.v)
proves `compiled_manager_verified` for all six cases, with either
outcome of the first getter and with the replacement already installed.
One free native frame suffices for a completion. In `BodyReturns`
the body increments the receiver, then the exit increments `None`.
Both increments are visible in the final log, newest first, even
though the two native activations can reuse the same space.
In `TruthRejects` Echo increments exception 13 before the truth
test raises 16. The final log still records 13.

[ManagerBounds.v](../examples/c_functions/ManagerBounds.v) combines
histories by taking the maximum space requirement of consecutive
calls. [ManagerRetains.v](../examples/c_functions/ManagerRetains.v)
uses the [Python method reductions](../theories/Palladium/ManagerReductions.v)
to distinguish Echo from the fallback. [ManagerReduction.v](../examples/c_functions/ManagerReduction.v)
checks capture, entry and final cleanup, and [ManagerHistory.v](../examples/c_functions/ManagerHistory.v)
assembles the individual histories. The history result for every
completion holds without the space premise.

### Reading the field before entry

The [two checked statements](palladium.md#checking-the-manager-expression)
run their header and suite on this same stack. In
[WithBindings.v](../examples/c_functions/WithBindings.v), `statement_runs`
relates completed executions to the named statements.
[WithContract.v](../examples/c_functions/WithContract.v) proves their
public Iris contract across the generated methods.
[WithHistory.v](../examples/c_functions/WithHistory.v) composes the
header and manager histories and skips the second action if the
header fails.

With a successful getter and Echo as the body,
[`statement_comparison`](../examples/c_functions/WithVerification.v)
exhibits both runs from the initial C state.

| Statement | Exit saved | Retains, newest first | Completion |
| --- | --- | --- | --- |
| `with x as x: return body(x)` | 5 | `[12, 2]` | Return 2 |
| `with x.field as x: return body(x)` | 14 | `[2]` | Raise 13 |

Each log records the actual increment imports. In the second run
Echo already retained 2 when the replacement exit failed. The
statement releases both the bound local and the discarded answer
through the logical ownership protocol. The private history records
increments only, so it cannot be used as a count of live roots.

### Continuing after suppression

For [two blocks](palladium.md#when-a-suppressed-exception-resumes-execution)
[CompiledSuppression.v](../examples/c_functions/CompiledSuppression.v)
applies the same client proof to this binding.
[SuppressionHistory.v](../examples/c_functions/SuppressionHistory.v)
adds the second space requirement only when the first call suppresses
an exception. In this example the second block then needs no native
space. It sees the new class and fails before entering C.
[`compiled_twice_verified`](../examples/c_functions/SuppressionVerification.v)
proves safety and exhibits a completed run. On the resumed path
the pending error is 17 and the only increment recorded is for 13,
the exception handled in the first block.

### Rebinding a local before catching an error

[StatementVerification.v](../examples/c_functions/StatementVerification.v)
runs the [nested assignments](palladium.md#following-a-rebound-local-through-suppression)
and [bare handler](palladium.md#calling-from-a-bare-exception-handler)
on the same mixed machine as the generated C Echo. Each execution
starts from the linked method table. The table and existing heap
bytes survive the calls.

| Path | Echo arguments in execution order | Caller sees |
| --- | --- | --- |
| Inner exit raises and the saved outer exit suppresses | 6, 13, 6 | Returns 6 |
| Inner entry raises and the saved outer exit suppresses | 13, 2 | Returns 2 |
| Entry raises 13 and the handler returns its input through Echo | 13 | Returns 13 with a clear indicator |
| Exit raises after Echo and the handler also raises | 6 | Pending 17 with `x` still bound to 6 |

[ShadowHistory.v](../examples/c_functions/ShadowHistory.v) and
[RescueHistory.v](../examples/c_functions/RescueHistory.v) record
increments newest first. An abandoned answer still contributes its
increment. These records describe calls to the imported `Py_IncRef`.
They give no final physical reference counts.
[StatementSafety.v](../examples/c_functions/StatementSafety.v) needs
room for one native frame to exhibit each run. The all-runs safety
proof works without a capacity assumption.

The [statement contract](../examples/c_functions/StatementContract.v)
hides the memory, log and installation proof. A client keeps the
public result and roots for the **updated** local vector.
[StatementBindings.v](../examples/c_functions/StatementBindings.v)
checks the implementation at every handler stack. A callee may
observe which exception is active. A failing fallback raises its
modeled exception without entering C. The dynamic descriptor and
fallback relations and the native imports remain explicit assumptions.

### Calling from finally

[FinallyVerification.v](../examples/c_functions/FinallyVerification.v)
links the [three cleanup programs](palladium.md#returning-through-finally)
to generated C Echo. On a normal path where both body and cleanup
return the manager, the native increments in execution order are 2,
12 and 2. The middle call comes from the saved exit with the `None`
object. The caller receives one result root to 2.

If exit raises after `echo(x)` returns field 6, the first increment
still happened. A rejecting cleanup can replace the error by 17.
If cleanup catches 17 and executes `return echo(x)`, the history
contains two increments on 6 and the caller sees a clear indicator.
[FinallyHistory.v](../examples/c_functions/FinallyHistory.v) composes
these histories for an arbitrary earlier log. Each call has already
released its native stack space when the next one starts. A single
available frame suffices to exhibit a complete execution.

The [native test](../examples/c_functions/check_c_functions.py)
also checks the observed local binding, active exception and returned
or raised object on CPython. The test uses the same C Echo for the
body and successful retry. The rejecting callee inspects
`sys.exception()` in Python.

[RaiseVerification.v](../examples/c_functions/RaiseVerification.v)
uses the same increment history as the bare handler. The difference
is an additional [bare raise](palladium.md#bare-raise) in cleanup.
After entry raises 13, a retry with Echo on that same identity still
increments it. The caller sees pending 13 instead of a returned
object. [RaiseHistory.v](../examples/c_functions/RaiseHistory.v)
proves that re-raising itself makes no C call. If the retry raises
17 while handling 13, cleanup propagates 17.

## More examples

| Python behavior | Consequence checked with generated C |
| --- | --- |
| [Checked nested calls](../examples/c_functions/NormalizedCallbacks.v) | [General safety](../examples/c_functions/NormalizedSafety.v) covers the lowered frames. [Arbitrary-depth relay](../examples/c_functions/NormalizedNested.v) needs space for `depth + 2` native methods to exhibit a run. |
| [Change a global inside a descriptor](../examples/c_functions/RelayHistory.v) | [The suspended relay](../examples/c_functions/NormalizedRelay.v) observes the nested result. The successful nested path uses two live native frames. |
| [Clear and retry](../examples/c_functions/RetryBounds.v) | [Recovery](../examples/c_functions/RelayRecovery.v) reuses frame space and the same function table. The clearing action is abstract. |
| [Pass a caught exception to a callback](../examples/c_functions/NormalizedHandler.v) | [Handler bounds](../examples/c_functions/HandlerBounds.v) and [the recovery proof](../examples/c_functions/RelayException.v) cover returning the exception itself and raising a replacement. |
| [Change defaults before binding a keyword](../examples/c_functions/KeywordCallbacks.v) | [Default history](../examples/c_functions/DefaultHistory.v) and [verification](../examples/c_functions/DefaultVerification.v) distinguish retaining object 12 from bypassing C after either descriptor fails. |
| [Short-circuit a nested argument](../examples/c_functions/FlowCallbacks.v) | [Lazy history](../examples/c_functions/LazyHistory.v) and [verification](../examples/c_functions/LazyVerification.v) show that an evaluated inner Echo leaves its increment even when the outer call fails its arity check. |
| [Select a descriptor getter](../examples/c_functions/FlowTailCallbacks.v) | [Getter history](../examples/c_functions/GetterHistory.v) and [verification](../examples/c_functions/GetterVerification.v) check liveness after class mutation and the exact C state when the getter raises. |
