# Executing extension modules

`PyModule_ExecDef` in `Objects/moduleobject.c:456–523` first obtains
the module's name. A missing, invalid or unencodable name can fail
before allocation, including when the definition has no slots. If
`m_size` is nonnegative and the state is absent, execution allocates
zeroed storage. A zero-byte request still installs a non-null marker.
Repeated direct calls reuse existing storage and run the slots again.
A negative size skips allocation.

The execution walk invokes each `Py_mod_exec` in order. It skips creation,
interpreter and GIL entries, including duplicates that the [creation
walk](module-creation.md) rejects. Unknown tags fail where encountered.
`stop_at_failure` proves that appending more slots preserves a failure
and its final world. There is no rollback of successful callbacks.

Each callback reports a C integer and an independent exception indicator.
`callback_ok` characterizes the single successful combination of zero
and a clear indicator. A nonzero return with an exception propagates
it. A nonzero return with no exception and zero with a pending exception
each trigger a diagnostic. The latter includes the original cause.

## Client obligations

The generic execution specification requires the declaration, a receiver,
a clear indicator and `admissible`. That premise must cover the callback
contracts, including compatibility of any existing state with the code
that accesses it. The pointer from `PyModule_GetName` is borrowed.
The profile also requires the underlying name to remain live through
later diagnostics, even across reentrant execution. The immutable
declaration can be shared and the mutable header is independent.

`client_error` composes execution with `PyErr_GetRaisedException`. The
result either owns the raised exception or is null. The indicator is
clear in both cases.

`client_load` calls `PyModule_FromDefAndSpec2` with the stable version,
tests its result, executes the returned object and releases it only
when execution fails. The `safe_load` premise requires each successful
creation to admit execution and the definition index to remain unchanged
during execution and any release. The proof returns the mutable header
for the final world, the declaration, and the specification receiver.
A successful load also returns ownership of the exact reference created.
On failure the `failed` lemma distinguishes an initial creation error
from an execution error followed by a potentially reentrant release with
the same exception pending.

The native tests check the marker, zeroed bytes, repeated state reuse,
callback order, positive failure statuses, cause chaining and effects
before an unknown tag. A free hook counts releases on all three paths
through the composed client.
