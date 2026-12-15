# CPython object initialization

[InitClients.v](../implementations/cpython/InitClients.v) connects the
[generated C clients](../examples/object_init/) to CPython 3.13.15.

* `wp_init_client` and `wp_init_var_client` prove the
  [fixed and variable initialization contracts](object-init.md)
  on an existing compatible object-domain block or a null pointer.
* `wp_allocate_fixed_raw` starts one step earlier. The client calls
  `PyObject_Malloc(16)` and passes the result directly to
  `PyObject_Init`. The proof follows the [allocator table](cpython-memory.md)
  through `_PyMem_RawMalloc` to a contract for libc `malloc`.
  This configuration selects the raw allocator for the object domain.
  The caller gets either a new object with no remaining payload bytes
  or a null result and a pending `MemoryError`.

## Headers and payload

The `init` mode of
[generate-cpython-runtime](../scripts/generate-cpython-runtime) extracts
the public functions and the setters and inline helpers from the
preprocessed `Objects/object.c`. It checks signatures against the
original and projected translation units. The LP64 projection embeds
a 16-byte `PyObject` at offset zero in the 24-byte `PyVarObject`.
The count, type pointer and signed size start at offsets 0, 8 and 16.

[InitStorage.v](../implementations/cpython/InitStorage.v) splits the
header from the rest of the aligned block. The block may exceed the
class's minimum size. [InitVar.v](../implementations/cpython/InitVar.v)
and [GCHeader.v](../implementations/cpython/GCHeader.v) follow the
writes through `Py_SET_SIZE`, `Py_SET_TYPE`, `Py_INCREF` and
`_Py_NewReference`. The successful result keeps the exact allocation
ticket, the type and optional size words, the upper half of the count
and all original payload bytes. The lower count word belongs to the
runtime's physical count invariant. Reference tracing is disabled.

## Object graph and failure

[InitApi.v](../implementations/cpython/InitApi.v) separates two
obligations from the C control flow. The runtime must install a new
instance after the header writes and report exhaustion on a null
input. The following proofs supply both obligations.

[InitGraph.v](../implementations/cpython/InitGraph.v) uses locations
as identities. The graph contains live rows only. Its counts account
for client roots and strong incoming edges, with no other external
references in this model. Class layouts come from a fixed profile of
ready ordinary classes with the stock allocation protocol.
`plain_fits` excludes preheaders and inline storage. A caller must
supply the class borrow, a valid class in the graph and compatible
storage. The proof uses exclusive access to the new count word to
derive freshness against every live row.

[InitCounts.v](../implementations/cpython/InitCounts.v) converts the
increment of the class count into a strong edge from the new object
to its class. It covers both ordinary and saturated class counts.
The new object's count of one corresponds to the caller's first
root. The result includes its object fact and records the optional
item count in the new world.

[InitReserve.v](../implementations/cpython/InitReserve.v) uses the
[interpreter's exception reserve](cpython-recovery.md) for the null
path. It runs `PyErr_NoMemory` with an initially clear pending field,
selects the head of the reserve or the last-resort singleton and
installs the exception. The object graph and size table stay
unchanged. Reserve and thread resources are held separately from the
plain-object graph. The theorems assume the required initial heaps
and function table entries. They do not construct an interpreter or
verify eventual deallocation.

## Stock allocation and custom slots

[GenericNew.v](../implementations/cpython/GenericNew.v) proves
`wp_PyType_GenericNew` for the extracted body in `Objects/typeobject.c`.
The call reads `tp_alloc` from the type at offset 304 and passes that
type and a signed zero. The proof needs no access to the argument
tuple or keywords. For a custom allocator, `allocator_access` must
establish the chosen slot's behavior including its callbacks and
exceptions. For a stock allocator, `default_access` derives the
required behavior from the ordinary allocation contract.

[GenericTrack.v](../implementations/cpython/GenericTrack.v) proves
the null check and conditional GC tracking in `PyType_GenericAlloc`.
[GenericApi.v](../implementations/cpython/GenericApi.v) specifies
what the private allocation worker must deliver before that check.

[GenericClients.v](../implementations/cpython/GenericClients.v)
discharges the worker obligation for ordinary classes without GC,
managed fields or inline storage. The class borrow includes actual
fields for the stock allocator slot, the flags and the two sizes.
`wp_generic_alloc_raw` and `wp_generic_new_raw` connect both generated
clients through all the following steps.

1. [GenericDimensions.v](../implementations/cpython/GenericDimensions.v)
   proves the signed increment of the item count, the preheader
   calculation and the inline-values test. The size inputs come from
   `tp_basicsize` and `tp_itemsize` at offsets 32 and 40.
   [GenericSize.v](../implementations/cpython/GenericSize.v) proves
   the `size_t` conversions, multiplication, addition and final
   eight-byte alignment in `_PyObject_VAR_SIZE`. The
   [bounds](../implementations/cpython/GenericBounds.v) follow from
   the public `generic_fits` premise, including the extra item.
2. [GenericMalloc.v](../implementations/cpython/GenericMalloc.v)
   follows `_PyObject_MallocWithType` and the object-domain
   allocation. Either the exact rounded allocation is available or
   the worker runs the exception reserve path.
3. [GenericPrefix.v](../implementations/cpython/GenericPrefix.v)
   checks the zero prefix path.
   [GenericZero.v](../implementations/cpython/GenericZero.v)
   proves that the worker passes the whole object body to libc
   `memset` with a zero byte. It then reads the item size to select
   the private fixed or variable initializer.
4. [GenericInstall.v](../implementations/cpython/GenericInstall.v)
   applies the same graph and count installation proof as the public
   initializers. The exposed payload is zero-filled, including the
   extra item and padding.
   [GenericReserve.v](../implementations/cpython/GenericReserve.v)
   restores the original class borrow and the interpreter state.

The `generic` generator mode checks signatures and field layouts and
links the feature and preheader helpers already extracted in
`ProtocolCode` and `GCNewCode`. The frontend lacks character
constants. The generator checks that the single `'\0'` in the
`memset` call is an `int` with value zero, substitutes `0` and
compares optimized native object code before and after the change.
The raw client proofs depend on libc contracts for `malloc` and the
zeroing call to `memset`. They assume the type's supplied metadata
and class fact. Type creation and readiness are outside the proof.

## GC allocation

[GenericGCClients.v](../implementations/cpython/GenericGCClients.v)
proves `wp_tracked_alloc_raw` and `wp_tracked_new_raw` for classes
with a 16-byte GC preheader, no managed fields and no inline values.
These are individual call theorems with the same public allocation
postcondition. The signed generation-zero allocation counter must
admit one more increment. This premise is separate from the bounds
on object size.

On success, [GenericGCStorage.v](../implementations/cpython/GenericGCStorage.v)
splits the two prefix words from the body. The object identity is the
address 16 bytes after the allocation base. The retained ticket
records the original allocator address and the full size.
[GenericGCPrefix.v](../implementations/cpython/GenericGCPrefix.v)
executes the real pointer addition and clears both words before
`_PyObject_GC_Link`. The later `memset` clears only the body.
[GenericGCInstall.v](../implementations/cpython/GenericGCInstall.v)
follows the [link and scheduling path](cpython-gc.md), then proves
initialization using the body layout. The type and instance acquire
the same graph edges and roots as in plain allocation.
[GenericGCAlloc.v](../implementations/cpython/GenericGCAlloc.v)
completes the outer GC test and calls `_PyObject_GC_TRACK`. The
resulting world records the object at the end of generation zero,
the changed allocation counter and the resulting breaker bits.

Allocation failure preserves the client object graph and collector
controls. Selecting a reserved exception may still append that
exception to generation zero. Both paths use the interpreter and
heap assumptions of the [reserve proof](cpython-recovery.md).
