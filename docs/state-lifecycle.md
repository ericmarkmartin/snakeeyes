# Low-level thread and interpreter lifetimes

[Runtime/StateLifecycle.v](../theories/Runtime/StateLifecycle.v) describes
six calls on a known attached worker. The [Iris contracts](../theories/Iris/StateLifecycle.v)
make the resources for a live, cleared or retired state explicit.
[Iris/StateRegistry.v](../theories/Iris/StateRegistry.v) gives one
implementation of those resources with exclusive ghost-map entries and
permanent records for retired identities.

## Spare thread states

`PyThreadState_New` can return null on allocation failure. Success
registers a fresh state for the current worker and interpreter without
attaching it. The caller receives the same saved-state resource that
the [thread API](thread-api.md) accepts for attachment.

The clearing rule covers an unattached spare on that worker. Its
destructors can reenter on the original state. `PyThreadState_Clear`
exchanges the saved-state resource for the permission to delete the
spare. `PyThreadState_Delete` then retires its logical identity.
`spare_cycle` checks this sequence on the scheduler and proves that
the original state is still current at the end.

The [Caesium proof](../examples/state_lifecycle/Proof.v) of
`client_temporary` branches on the result of allocation. The failure
branch returns zero. The success branch clears the spare, deletes it and
returns one. The [native test](../examples/state_lifecycle/inspect.c)
also temporarily runs on a spare to install a capsule in its dictionary.
The destructor checks that the original state is current during clearing.

## Interpreter states

[CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Python/pystate.c#L667-L769)
can exit the process if interpreter allocation or its audit event fails.
The contract for `PyInterpreterState_New` requires evidence excluding
those failures. It returns a **raw** interpreter. Initialization of its
Python fields requires an additional runtime transition. In particular,
[clearing](https://github.com/python/cpython/blob/v3.13.15/Python/pystate.c#L772-L923)
uses the target's namespace dictionaries.

The clearing profile covers an initialized, quiescent target with no
remaining thread registrations and a separate active caller. The
binding must justify exclusive teardown and safe callbacks. The
[model of auditing](../theories/Runtime/Audit.v) supplies both events
with empty argument tuples. A rejected clear event has its error
discarded before cleanup continues. Deletion consumes the resulting
cleared-state permission.

The [C contracts](../theories/CAPI/StateLifecycle.v) verify all six
[forwarding clients](../examples/state_lifecycle/state_lifecycle.c).
The [native checks](../examples/state_lifecycle/check_state_lifecycle.py)
exercise raw interpreter allocation and its audit event in a child
process that exits directly. Interpreter clearing and deletion are
covered by the proofs only. A test of those operations would first
need an initialized target meeting the teardown preconditions.
