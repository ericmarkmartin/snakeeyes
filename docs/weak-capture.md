# Borrowing and locking weak references

[The Iris contracts](../theories/Iris/Weakrefs.v) cover reference and
proxy creation, borrowing a target, acquiring a strong reference and
deallocator cleanup. [The C binding](../theories/CAPI/Weakrefs.v)
proves equivalences with the existing Caesium specifications.

| Operation on a valid weak reference or proxy | Live target | Dead target |
| --- | --- | --- |
| `PyWeakref_GetObject` | Borrowed target | Borrowed Python `None` |
| `PyWeakref_GetRef` | Status 1 and one owned target reference | Status 0 and a null output |

An invalid argument can raise. The `PyWeakref_GetRef` error branch
returns status −1 and recovers writable storage. No value is assumed
for the slot. CPython 3.13.15 clears it on this path in
`Objects/weakrefobject.c`, but the proof of `client_lock` avoids
reading it. The C binding owns the slot and the status encoding. The
language-independent result distinguishes target, absence and error.

`client_weak_roundtrip` creates a callback-free weak reference, calls
`client_lock` on it, then releases the temporary. The new weak reference
can reuse an existing object. The receiver remains live and no
intervening call changes the world, so the read must succeed if creation
succeeded. The two lemmas in
[Runtime/WeakCapture.v](../theories/Runtime/WeakCapture.v) identify the
returned strong reference as the original receiver and show that an
exception can only come from creation. Dropping the temporary still
admits effects. The [native tests](../examples/weakrefs/check_weakrefs.py)
check the reference count, weak-reference count, acquisition failure
and lifetime across the last owner for fresh and reused temporaries.

Cleanup requires a deallocator resource. `clear_storage_equiv` connects
the public cleanup contract to the
[object graph implementation](../theories/Iris/WeakCleanup.v) with
identifiers as handles. This preserves its deallocator permission,
retired object evidence, notification protocol and pending exception.
For details on the registry and on disconnected references after cyclic
collection, see [weak storage](weak-storage.md) and
[cyclic weak references](cyclic-weakrefs.md).
