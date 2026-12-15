# Queued asynchronous exceptions

`PyThreadState_SetAsyncExc` takes an unsigned long thread identifier.
The [3.13.15 implementation](https://github.com/python/cpython/blob/v3.13.15/Python/pystate.c#L2387-L2424)
searches the caller's interpreter by the value returned by
`PyThread_get_thread_ident`. The state number from `PyThreadState_GetID`
has a different purpose. Several states can share the raw lookup key.
[Runtime/AsyncExc.v](../theories/Runtime/AsyncExc.v) records the first
match in the registry snapshot used by the call.

A return value of zero means there was no match. One means a state
was selected and its slot exchanged. Passing null requests cancellation.
Neither result establishes delivery to Python code.

## Cleanup can change the answer

The caller keeps its input. The runtime retains the new object, exchanges
the queued reference under the registry lock, releases that lock and
then drops the displaced reference. That last step can run a finalizer
which makes its own request. Notification follows cleanup.
`previously_empty` proves that an initially empty slot contains the
requested value afterward. `changed_during_cleanup` characterizes the
case where cleanup changed that value again.

[Iris/AsyncStorage.v](../theories/Iris/AsyncStorage.v) gives each slot
an exclusive permission and an optional root. `exchange_slot` hands the
displaced root to cleanup and preserves the caller's reference.
`reentrant_cancel` checks a nested cancellation with both references
still accounted for. These operations preserve the caller's synchronous
[exception indicator](exception-stack.md).

The [binding-independent contract](../theories/Iris/AsyncExc.v) requires
a current state and evidence that any selected target stays valid through
cleanup and notification. The binding supplies that protection and the
registry snapshot. A repeated raw ID carries no proof of a worker
generation or of the same match on two successive calls.

## Checked clients

The [Caesium binding](../theories/CAPI/AsyncExc.v) and
[client proofs](../examples/async_exc/Proof.v) cover setting, cancelling
and composing the two requests. The [native checks](../examples/async_exc/inspect.c)
exercise replacement, aliasing and reference counts on the calling thread.
They cancel the request before returning to Python and confirm that a
pre-existing synchronous exception is unchanged.
