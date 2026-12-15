# Legacy integer TLS keys

These six deprecated functions remain in the pinned Stable ABI. They
share the [worker-local cell protocol](thread-local.md) with TSS.
A logical key identifies one allocation even if its integer is reused.
A live key with the matching generation is required for every access.

The [runtime profile](../theories/Runtime/LegacyTLS.v) covers the
[pthread implementation](https://github.com/python/cpython/blob/v3.13.15/Python/thread_pthread.h#L874-L950).
When a native key cannot be represented safely as an `int`, creation
always returns `-1`. Even on a compatible target, allocation or
conversion can fail. A successful result can be zero. The
[client proof](../examples/legacy_tls/Proof.v) checks the sign and
releases the key only on success.

The [Iris rules](../theories/Iris/LegacyTLS.v) distinguish deleting
a key from clearing the current worker's value. The latter discards
the return code of `pthread_setspecific(key, NULL)`. With
`ClearMayFail`, the value can remain unchanged. With
`ClearSucceeds`, the [binding](../theories/CAPI/LegacyTLS.v)
proves a following read returns null. Both profiles assume valid
key deletion and preservation of the old value on failed writes.

`PyThread_ReInitTLS` has an empty body on this backend. The rule
frames arbitrary client resources across that call. Restoring the
runtime and worker registry after a fork is a separate operation.

The [native check](../examples/legacy_tls/check_legacy_tls.py) runs
with two workers on the compatible pthread target and covers
overwriting, clearing, recreation, and the empty reinitialization call.
