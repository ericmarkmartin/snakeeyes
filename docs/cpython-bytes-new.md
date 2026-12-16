# Bytes constructors

`BytesNewClient.wp_client_sized_bytes` proves the existing
`sized_input_spec` for the generated Limited API wrapper
`client_sized_bytes`. Its implementation is the CPython 3.13.15
`PyBytes_FromStringAndSize` body. The proof uses the same
`CopyBytes Bytes` operation as the abstract client proof in
`examples/codecs/Proof.v`.

## Control flow and storage

* Negative counts call `PyErr_SetString` with the `SystemError`
  binding and the negative-size diagnostic before any source test.
  `wp_PyBytes_FromStringAndSize_negative` covers this path separately.
* Zero returns the address of the empty object inside
  `_PyRuntime.static_objects.singletons`. The WP accepts any source
  pointer and does not read it.
* A non-null source of length one selects one of 256 cached records.
  The proof reads the octet through a fractional permission, verifies
  its mask and proves the address in the 48-byte-stride array.
* A null source with positive length, including one, allocates private
  storage. A non-null source of length at least two also allocates and
  copies exactly the requested length. Embedded NULs are data.
  `wp_PyBytes_FromStringAndSize_regular` returns the caller's source
  permission on both success and failure.

`_PyBytes_FromSize` checks the addition of the 33-byte overhead.
Sizes above `PY_SSIZE_T_MAX - 33` reach the overflow diagnostic.
For smaller requests the exported body selects `PyObject_Malloc`.
On allocation failure it calls the memory-error reporter. Successful
initialization invokes `_PyObject_InitVar`, sets the invalid hash to
−1 and writes the trailing zero before any payload copy. The resulting
`bytes_record` retains the allocation ticket, the type field, the
count of one with its upper half, the length, hash and sentinel.
A null source leaves the payload unspecified.

The object header occupies 32 bytes. The allocation requests
`33 + n` bytes, while the target's `sizeof(PyBytesObject)` is 40.
Caesium checks the full record bound on member access. From seven
payload bytes onward, `bytes_bounds_large` proves this from the
requested extent. For one to six bytes the allocator must provide
an additional bound, for example by describing its rounded backing
block. The proof still owns exactly the requested payload. This
extra condition applies only on paths that allocate.

## What the caller supplies

The exported contract consumes an initialized source buffer. The
null-source storage service and negative sizes have separate WPs.
`BytesNewRegistry.bytes_registry` connects cached addresses and fresh
records to a caller's object identities, logical roots and codec
model. On a fresh success, registration receives the actual bytes,
header, allocation and incremented class count. On failure it recovers
the original class count and records the exception. The registry
supplies the world's `copy_effect` transition and its buffer view.
The proof derives the encoded C result and restores the input
permission. It does not construct the entire runtime registry or
initialize static data.

`BytesGrowth.writer_with_bytes` discharges the constructor call for
[writer growth](cpython-bytes-resize.md). The writer borrows the
type cell and payload, then reassembles the private record on close.
[Last-reference dispatch](cpython-object-drop.md) supplies the release
WP for that record on the static bytes-class profile. Requests
above the 512-byte stack capacity always meet the 40-byte bound.

The linked theorem uses actual `PyObject_Malloc` dispatch under a fixed
object-domain table and a callback contract. Initialization needs the
class count and disabled reference tracer. The diagnostic bindings,
pending exception services, allocator callback and
`MemCopyModel.memcpy_body` remain explicit dependencies.

## Translation checks

The `bytesnew` generator extracts four bodies from
`Objects/bytesobject.c`, including `bytes_get_empty` and
`set_ob_shash`. It checks signatures, the type and offset of each
accessed field, and the dimensions and stride of the singleton table.
The target compiler checks all 256 values of `(int)(char)i & 255`
against the unsigned interpretation used by RefinedC.

The generator names both diagnostic literals. On that translation
unit it compares native object code across removal of three disabled
assertions and the hash diagnostic pragmas, expansion of the three
`offsetof` expressions to the checked offset 32, and spelling the
zero terminator as integer zero. This check is specific to the pinned
toolchain. The Rocq proof concerns the translated Caesium bodies.
The calloc branch internal to `_PyBytes_FromSize` is outside this
exported call path.

## The C string constructor

`BytesStringClient.wp_client_unsized_bytes` proves `unsized_spec` for
`examples/codecs/client_bytes`. The generated client calls
`PyBytes_FromString`. Its CPython body scans the source with `strlen`
and checks the unsigned result against `PY_SSIZE_T_MAX - 33` before
converting it to a signed length. The overflow diagnostic here uses
the literal “byte string is too long”. This entry needs its own
`bn_overflow_msg` address when linked alongside the sized constructor.

The empty and one-byte cases return the same singleton addresses
proved for the sized entry. A one-byte C string has a nonzero octet.
For longer strings CPython uses `PyObject_Malloc` directly, initializes
the object and hash, then copies exactly `size + 1` bytes. That copy
includes the terminator. `BytesStringCopy` proves the addition stays
in range and combines the destination payload and final byte into one
contiguous region. `BytesNewAmount` supplies the shared unsigned
overflow test and the allocation size for both constructor bodies.

`wp_client_bytes_prefix` takes a fraction of an arbitrary terminated
sequence. It proves that only the prefix up to the first zero enters
the logical copy operation, and returns the whole input fraction.
The underlying service for `strlen` reads a zero-free sequence and
its terminator. The registration interface uses the sized
constructor's in-range permissions and an explicit error service for
larger unsigned inputs.

`BytesStringRoundtrip.wp_bytes_prefix_then_views` takes a prefix of
at least seven bytes within the allocation limit. It links the
generated constructor client to both
[bytes view clients](cpython-bytes-view.md). They borrow that prefix
at the same address. The call with no size output succeeds because
the copied prefix contains no zero. Closing the loans enables the
last-reference release and free callback. A failed allocation uses
the memory-error reserve. The source fraction and the unused output
slot are restored on this failure. The theorem assumes the same
static class, disabled tracer and allocator services as the counted
example, plus the `strlen` contract.

The `bytesstring` generator checks the signatures, ABI, singleton
address calculations and byte mask using the common constructor
checks. It compares native object code after removing three disabled
assertions and the hash diagnostic pragmas and replacing two
`offsetof` expressions with the checked offset. Native tests compare
all 255 possible nonzero singleton identities between the two
constructors and verify longer copies survive mutations of the source.
