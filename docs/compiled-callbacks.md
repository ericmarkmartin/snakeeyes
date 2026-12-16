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
