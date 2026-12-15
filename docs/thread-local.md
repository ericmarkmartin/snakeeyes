# Thread-specific storage

A `Py_tss_t *` has a lifetime and an initialization state. Allocation
returns a dormant key or a null pointer. Creation can fail or produce
a live key. Repeating creation on a live key preserves every value.
Deletion clears the key across all threads and leaves it ready for
creation. Free accepts null and includes deletion for a live key.

The [pure model](../theories/Runtime/ThreadLocal.v) distinguishes two
kinds of reuse.

* Each deletion of a live key advances its logical epoch. Recreating
  the key at the same address yields empty cells.
* Each [worker generation](thread-ownership.md) on a native thread ID
  has its own cell, independent of the attached Python thread state.

The binding must establish that the executing worker really has the
specified logical identity. A worker can use its cell while detached
from Python. A numeric native ID alone gives no such authority.

## Permissions

The [Iris contracts](../theories/Iris/ThreadLocal.v) require the whole
key permission for creation, deletion, and free. A fractional share
allows checking initialization and using a worker's own exclusive
cell. The caller can request empty cells for any finite set of workers
when creating a key. The [ghost storage](../theories/Iris/LocalStorage.v)
also supports issuing a cell for an unrepresented worker later. The
`isolated_write` proof preserves a second worker's cell. The
`recreate_key` proof keeps an obsolete claim while a fresh claim at
the next epoch reads empty. Every usable claim requires a matching
permission for a live key.

The [C binding](../theories/CAPI/ThreadLocal.v) follows the pinned
[allocation functions](https://github.com/python/cpython/blob/v3.13.15/Python/thread.c#L179-L209)
and [pthread backend](https://github.com/python/cpython/blob/v3.13.15/Python/thread_pthread.h#L953-L1002).
It assumes valid pthread keys, successful native deletion, and that a
failed set leaves the previous value unchanged. A successful set
stores the raw address. A read yields no permission to dereference
that address, and deletion runs no destructor for the stored data.
The surrounding program must keep the pointed-to data valid for its
uses. The C binding also relies on the runtime to associate each
live logical key with a valid opaque allocation.

[Generated client proofs](../examples/thread_local/Proof.v) cover
all seven operations, a delete-and-recreate client, and a client that
reads back a successful set. A null result of that last client can
mean either failure or a successful null write. The
[native check](../examples/thread_local/check_thread_local.py)
uses the same two live workers before and after recreation.
