# Collecting after a context manager

The [manager execution](manager-execution.md) proof gives the caller a
graph with the resulting pending indicator. A collector also needs the
exact root multiset and full record facts.
[ManagerTrace.v](../theories/Iris/ManagerTrace.v) retains both. Its
`trace_as_public` rule recovers the caller's view.
[CountedGraph.v](../theories/Iris/CountedGraph.v) separates the pending
exception's root from the other roots and tracks releases even when
several references name the same object.

[ManagerSweep.v](../theories/Iris/ManagerSweep.v) proves a stronger rule
for the same `script_manager` binding. If the initial roots comprise
a multiset R and one temporary manager reference, `trace_script_manager`
returns exactly R plus one root for the outgoing exception, if any.
This counts logical roots held by the runtime and its clients.
Internal strong edges remain in the object records.

`execute_and_sweep` follows the call with the verified mark and sweep
operation. It returns all surviving facts and a persistent retirement
token for each unreachable object. The [ten checked cases](../theories/Iris/ManagerRetirement.v)
compute the precise retired set. In the propagation case the same
exception is held by the surrounding handler, the pending indicator
and the callback pool. Its multiplicity is exactly three.

## Keeping the manager for a second call

[ManagerReuse.v](../theories/Iris/ManagerReuse.v) proves a second run
after the caller duplicates its reference. On the first invocation
the body overwrites the class exit method. The saved original exit
suppresses the body error. Collection reclaims the old method and
both temporary wrappers. The manager survives through the caller's
remaining reference.

The next invocation finds the replacement. The script checks for
the original target, so this time the exit call raises its distinct
wrong-target exception. Reusing a cached original method would have
suppressed the error again. The second collection retires the manager
and the two newly allocated wrappers. The proof retains retirement
tokens for both collections.
