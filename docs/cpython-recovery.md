# CPython out-of-memory recovery

[ReserveConstructor.v](../implementations/cpython/ReserveConstructor.v)
links the generated [C function clients](../examples/c_functions/) to
both outcomes of a 72-byte object allocation. The result
`wp_create_echo_reserved` starts with one current thread, a clear
exception indicator, an interpreter with a generation-zero list and a
reserve of `MemoryError` instances. The method definition must be
valid for `METH_O` and point to the verified echo callback.

* On success the constructor publishes a fresh builtin. The proof
  provides a WP for `client_direct` on exactly the returned pointer.
  That call uses the getters and the callback, returns the supplied
  argument and gives the caller an additional root for it.
* A null allocator result leads to a null return, the selected reserve
  exception in the thread's pending field and an unchanged function
  table. The caller retains its argument. The allocation counter and
  breaker bits are unchanged, even if an exception joins the GC list.

## How the exception is obtained

[NoMemoryGuard.v](../implementations/cpython/NoMemoryGuard.v) and
[NoMemory.v](../implementations/cpython/NoMemory.v) follow the guard
in `_PyErr_NoMemory`. The global `PyExc_MemoryError` points to an
initialized class with a live metaclass. Its type differs from null,
so the fatal diagnostic is unreachable. The helper calls
`get_memory_error(0, NULL, NULL)`, which cannot take its fresh
allocation path. [ReservePool.v](../implementations/cpython/ReservePool.v)
represents the free list as a chain linked through the unused
`dict` field of each exception. The stored count equals its length.

| Free list | Exception returned | Remaining list | Generation zero |
| --- | --- | --- | --- |
| `p :: rest` | `p` | `rest` | Appends `p` |
| Empty | Interpreter's last-resort singleton | Empty | Unchanged |

[ReservePop.v](../implementations/cpython/ReservePop.v) proves the
head update, signed count decrement, dictionary reset, assignment of
the global empty tuple to `args`, reference initialization and GC
tracking. A free node provides writable count and argument fields
and two zero GC words, including clear flags. Reference tracing is
disabled. [ReserveSingleton.v](../implementations/cpython/ReserveSingleton.v)
proves the empty branch through `Py_NewRef`. The pool interpretation
requires a saturated count and the correct class for the singleton.
The initializer is in `Include/internal/pycore_runtime_init.h`.

[NoMemoryApi.v](../implementations/cpython/NoMemoryApi.v) proves that
`_PyErr_SetRaisedException` transfers the returned reference into
the thread's pending field. `Py_XDECREF` follows its null branch for
the previous indicator. [ReserveHeap.v](../implementations/cpython/ReserveHeap.v)
proves `wp_reserve_client` through the generated
[`client_no_memory`](../examples/errors/) and `PyErr_NoMemory`.
The proof computes the selected address and both list updates from the
heap. Its corollary `wp_reserve_client_api` meets the
[error contract](../theories/CAPI/Errors.v) for any pure model that
permits this transition and identifies the exception class.

## Removing a private tuple after reporting an error

Suppose the youngest generation ends in a newly allocated tuple
`p`, and a second allocation fails. The error reporter may put a
reused exception `q` immediately after `p`. Cleanup must remove `p`
while keeping `q` tracked and its reference in the pending field.
The last-resort case needs no new link.

[GCInsertion.v](../implementations/cpython/GCInsertion.v) splits the
circular list at its tail. It retains the pointer values that the
untracking code will load, including the previous link. A numerical
address alone suffices for some accounting rules but cannot justify
that pointer load. The plain-link specialization of the generated
tracking helper supplies this evidence. Appending `q` changes the
successor used by the removal proof.

[ReserveRollback.v](../implementations/cpython/ReserveRollback.v)
tracks those links through the same reserve pop and exception
transfer as the ordinary rule. A single heap supports two alternative
continuations. Allocation success closes the list. Failure reports
the exception and hands the exact neighbors to cleanup.
[TuplePending.v](../implementations/cpython/TuplePending.v) then proves
that dropping the vacant tuple restores the occupied bucket and
leaves the generation and pending reference obtained by consuming the
original reserve. In particular the pending exception survives the
public `Py_DecRef` call.

## Allocation and fresh identity

[ReserveAllocation.v](../implementations/cpython/ReserveAllocation.v)
covers both failure paths. `wp_gc_alloc_overflow` handles a basic
size too large for the 16-byte prefix without calling an allocator.
`wp_gc_new_reserved` handles the ordinary and defining-class layouts
through [allocation dispatch](cpython-memory.md).
[ReserveLink.v](../implementations/cpython/ReserveLink.v) lets
[GC scheduling](cpython-gc.md) inspect the same pending field that
recovery updates on failure. The two outcomes also use the same
thread-local pointer, interpreter and generation list. `ready_shared`
splits one read permission for the global tracer field between the
initialization and recovery proofs.

The constructor uses Caesium locations as object identities.
[FreshStorage.v](../implementations/cpython/FreshStorage.v) derives
freshness from the initialized count of one. An existing live row
would require another permission for the same count, which contradicts
exclusive ownership. This specialization assumes no retired rows and
zero outside references at unused identities. The ordinary type must
be a class with a saturated count and the expected GC layout. The
single-call rule requires enough signed counter range for one
increment. The public constructor postcondition hides the final
generation list existentially. The lower-level reserve and tracking
proofs expose the exact changes.

## Extraction and scope

The `nomemory` and `memoryerror` modes of
[generate-cpython-runtime](../scripts/generate-cpython-runtime)
take the release-build definitions from `Objects/exceptions.c` and
`Python/errors.c` in CPython 3.13.15. The generator checks prototypes
and nested C layouts.
[ReserveFields.v](../implementations/cpython/ReserveFields.v) checks
the resulting offsets in Caesium. The exception state starts at byte
82640 of the interpreter, the last-resort object at byte 194552 and
the shared empty tuple at byte 88320 of the global runtime. The
generator removes the two no-op lock expressions in the GIL build.
It checks the sole fatal diagnostic and gives C's implicit
`__func__` array a named declaration with the same function name.

The client theorem needs the linked function table, initialized heap,
registered method, aligned allocation callback and the three compiler
atomic contracts from the scheduler proof. For an object domain using
the malloc backend, [RawMemoryGC.v](../implementations/cpython/RawMemoryGC.v)
proves `creation_code_raw`, which supplies the callback through
`_PyMem_RawMalloc` given an aligned C library allocation. Interpreter startup,
reserve replenishment, replacement of an already pending exception,
tracing, collection and deallocation are outside this result.
