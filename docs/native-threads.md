# Native thread identity and stack settings

[Runtime/NativeThreads.v](../theories/Runtime/NativeThreads.v) associates
two numeric observations with a live [worker generation](thread-ownership.md).
The binding must relate the executing native thread to that logical
worker for the duration of the call.

| Query | Meaning on the Linux target |
| --- | --- |
| `PyThread_get_thread_ident` | Pthread identifier used for asynchronous exception lookup |
| `PyThread_get_thread_native_id` | Kernel thread ID |
| [`PyThreadState_GetID`](thread-api.md) | Python thread-state number |

The first two calls support detached workers. The result alone does
not establish that a worker is still alive. Reusing a numeric ID also
gives no permission to resume an older generation's saved state.

Both queries can initialize the native thread library. The [Iris proofs](../theories/Iris/NativeThreads.v)
show that explicit initialization followed by an identifier query
requires at most one initialization effect.

## Stack size

The setting belongs to the current interpreter and controls future
thread creation. Zero restores the default. The
[pthread implementation](https://github.com/python/cpython/blob/v3.13.15/Python/thread_pthread.h#L833-L871)
rejects nonzero sizes below 32 KiB when configurable stacks are supported.
Larger sizes still require platform validation. The rejected and
unsupported branches leave the old size unchanged.

The [C binding](../theories/CAPI/NativeThreads.v) and
[client proofs](../examples/native_threads/Proof.v) cover the individual
calls and a client that sets a size and immediately reads it back.
[Native checks](../examples/native_threads/check_native_threads.py)
compare both identifiers with Python on two live workers and restore
the original setting after checking successful and rejected requests.

## Thread information

`PyThread_GetInfo` returns a strong reference to a three-field
[struct sequence](../theories/Runtime/StructSequence.v) or reports an
exception. The version field can be Python `None`. The contract
requires evidence that initialization of the built-in type is safe.

The pinned [getter](https://github.com/python/cpython/blob/v3.13.15/Python/thread.c#L234-L251)
calls the built-in struct-sequence initializer. The
[static type registry](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L201-L267)
expects initialization once per type and interpreter. Startup has
already called the getter to populate `sys.thread_info` when the
Python test runs. The test inspects that value. The forwarding
[client](../examples/native_threads/native_threads.c) for this call is
verified under its precondition and is not invoked again by the test.
