# CPython exception fields

The `exceptionfields` mode extracts the four field getters, four
setters, `PyExceptionClass_Name`, `_PyBaseExceptionObject_cast` and
`BaseException_set_tb` from CPython 3.13.15's `Objects/exceptions.c`.
The generated module retains the preprocessed source for comparison.
The extraction checks all signatures, the globals and the layout of
`PyBaseExceptionObject` against the pinned headers. The four pointer
offsets are 24 for `args`, 40 for `traceback`, 48 for `context` and
56 for `cause`. The suppression flag occupies one byte at offset 64.

NDEBUG removes the instance and class assertions. The caller supplies
a valid receiver. The generator gives the two traceback diagnostics
names, spells out the checked pointer types inferred by `__typeof__`
and removes the unused parameter attribute. The sole access to the
plain `char` flag is a store of the representable constant 1. The
translation uses an explicit unsigned byte there. The last three
changes are checked together for identical native object code on the
pinned target. The proofs concern the generated Caesium bodies.

## Borrowing a field

`ExceptionFieldCell` and `ExceptionFieldRead` prove the internal cast
and all four accessor bodies up to the call to their reference helper.
They preserve the actual pointer bytes, including the two Caesium
representations of a null pointer. `ExceptionFieldPromote` runs
`_Py_NewRef` for arguments and `_Py_XNewRef` for nullable fields,
through the underlying increment. `ExceptionSlotRead.wp_graph_field`
supplies the count word from the graph on a live target. It returns
the original field, the exact result and the updated physical counts.
The same proof applies to [arguments, cause and traceback](cpython-exception-values.md).

## Replacing a context

`ExceptionExchange` proves the order of the operations in
`Py_XSETREF`. The destination address and old pointer are evaluated
once. The writer installs the raw new pointer before passing the
saved one to `Py_XDECREF`. `ExceptionFieldAssign` proves the common
assignment path in `PyException_SetArgs` and `PyException_SetContext`.
Only the former increments the argument before the exchange.

`ExceptionContextState` combines the [registered context
ledger](../theories/Iris/RegisteredContext.v) with the real field and
both halves of every tracked count word. The address map is injective
and non-null. Each live count includes incoming edges, ordinary roots,
the indicator's own occurrence and any references outside the model.
`ExceptionContextCounts.exchange_counts` moves the incoming root to
the field and the displaced edge to a stack temporary without a
counter update. This works when the values coincide, the field refers
to its receiver or an indicator refers to one of the same objects.

`ExceptionContextDrop` executes the pinned nullable decrement and
the [checked sign-bit path](reference-counts.md). A null pointer
does nothing. A surviving object returns its exact logical count
ledger with the permitted immortal overcount. A last mortal drop
passes the new field, graph, remaining roots and zero count to a
deallocator obligation. A callback can reenter before returning.
The current profile uses a fixed pool of identities. The callback
must restore a state representable by that pool. In particular,
retiring an identity permanently would require a more general pool.

`ExceptionContextApi.wp_client_get_context` and
`wp_client_set_context` establish the existing
[API contracts](../theories/CAPI/ExceptionFields.v) for the generated
clients. The model identifies the receiver and permits the store and
the unchanged-world release case. The general setter also takes the
last-drop obligation. It states the installed value at commit and
allows another change during the release.

`ExceptionContextClients.wp_context_assign_back` links both generated
wrappers to the extracted bodies without that obligation. Reinstalling
the getter result leaves a strong edge to every non-null target. The
call pair restores the same world, root ledger, field and pending
exception. `wp_context_store_fetch` proves the opposite order when
the displaced object still has a root, incoming edge or external
reference after the store. Neither result assumes that the setter
or getter already satisfies its API contract.

## A nested clear with a suspended exception

`ExceptionContextClear.wp_context_clear` verifies the generated
`client_clear_context`. A strong getter result keeps the object live
while the setter installs NULL. The client drops the temporary through
the real `Py_DecRef`. Only this second drop can reach the deallocator.
The two operations may decrement the same physical word. Both accept
either supported representation of NULL.

`SuspendedIndicator` checks the actual thread-local read,
`PyErr_GetRaisedException` and `PyErr_SetRaisedException` around a call.
The nested operation receives the cleared thread field and returns it
empty, so restoring the saved pointer can only release NULL.

`ExceptionContextProtected.wp_clear_saved_context` combines these
bodies with both generated clients and the registered root transfer.
When the initial context and the pending exception denote the same
object, its suspended root prevents a finalizer even on the second
drop. The final state has an empty context, the original pending
exception and exactly the original ordinary roots. The specialization
also covers an empty initial context and indicator. The more general
`wp_context_protected_clear` accepts a different indicator when the
old context has a surviving reference after the clear.

The nested proof starts at callback entry with the represented heap
and a separate root for the receiver. It establishes the concrete C
operations a callback can perform. [Finalizer dispatch](cpython-finalizer.md)
establishes the connection to CPython's temporary resurrection
path for a non-null context shared with the indicator.
