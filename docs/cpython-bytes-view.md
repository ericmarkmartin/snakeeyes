# CPython bytes views and the lifetime of a temporary

`BytesViewClients.wp_client_bytes` and `wp_client_bytes_size` prove the
[string buffer contracts](string-buffers.md) for the generated Limited
API clients. They link to the translated CPython 3.13.15 bodies of
`PyBytes_AsString` and `PyBytes_AsStringAndSize`.

## Outcomes and storage

Both functions test the bytes subclass bit in the actual type flags.
An accepted object provides its inline `ob_sval` at offset 32. The
address-only path needs no size field. The counted path reads
`ob_size` via `PyBytes_GET_SIZE` and `Py_SIZE`, including when a
subclass overrides Python's length operation.

The status-returning call has four distinct cases.

* A missing data output calls `_PyErr_BadInternalCall` before the
  receiver type is inspected. The size slot is untouched.
* An incompatible object takes the type error path. Both output slots
  retain their incoming contents.
* An accepted object with a size slot writes the address and the full
  size, including any embedded zero bytes. This path needs no `strlen`.
* An accepted object without a size slot writes the address and checks
  the C string length. An embedded zero causes a value error. The
  caller still receives a loan for the original bytes at the stored
  address.

`BytePrefix` splits a terminated buffer at its first zero. The external
`CStringLength.strlen_bytes` contract only needs a fraction of that
prefix and the zero byte. The proof frames the remaining bytes,
reassembles the buffer and shows that the comparison fails exactly
when a zero occurred inside the payload. The generated expression
evaluates `strlen` before the size getter. The proof uses disjoint
permissions for the byte read and the header read.

`BytesViewProtocol` describes the obligations of a runtime binding.
It relates the logical contents and address to the physical row,
including the terminator and a bound for the 40-byte struct. The
runtime must provide the exception services and restore its state
when the read permission returns. On the embedded-zero path it must
also preserve the stored address and readable contents through
exception creation. `BytesLoan.lend_bytes` splits a caller's fraction
in half, so even an initially exclusive allocation yields a read-only
loan. The pointer's nonzero address follows from the memory permission.

## A generated client that allocates, reads and releases

`examples/string_buffers/string_buffers.c` contains `client_copy_first`.
It creates a bytes object from a sized input and, if creation succeeds,
obtains the counted view. It saves the first unsigned byte as an int,
calls `Py_DecRef` on the bytes object and returns the saved int. An
empty payload exposes a readable zero in the first position. An
allocation error returns −1 without calling either later operation.

`Proof.wp_client_copy_first` combines the three C API contracts.
An owned object must support a pointer test and a reversible loan of
the receiver. The bytes constructor's success guarantee proves that
the counted view succeeds. The release continuation becomes available
after the byte load closes the read loan. The proof covers every
representable input length matching the source bytes.

`BytesViewDispatch.wp_client_copy_first_dispatch` instead supplies the
implementation of each call along a concrete fresh-allocation path.
The proof uses the [counted constructor](cpython-bytes-new.md), its
copy and trailing zero store, the bytes view, and the exported
`Py_DecRef` through `Py_XDECREF`, `Py_DECREF` and
[last-reference dispatch](cpython-object-drop.md). It preserves the
full type and size cells for the final free. Both `PyObject_Malloc`
and `PyObject_Free` use one fixed object allocator table. An allocation
failure enters CPython's `PyErr_NoMemory` reserve path. Both exits
return the input fraction, saturated static class count, type fields
and disabled tracer resource.

This theorem accepts lengths from 7 through `PY_SSIZE_T_MAX - 33`.
For these lengths the requested allocation of 33 plus the payload
length covers the full record automatically. The more general
`BytesViewCycle.wp_client_copy_first_fresh` handles lengths from two
with an explicit bound for shorter allocations, and accepts a service
for the overflow or allocation diagnostic. The zero and one-byte
cases use the API-level theorem. The independent
`wp_client_copy_first_negative` links the constructor's negative-size
path and takes a system-error setter WP.

The physical results assume the installed allocator callback
contracts, the memory-copy model, the static class fields and slots,
and the reserve bindings. No mutable reference to the copied object
survives its release.

## Extraction and checks

The `bytesview` generator reads `Objects/bytesobject.c`, checks
function signatures and field layouts against the pinned C sources,
and names the filename and two diagnostic literals. It checks the
bad-output location at line 1268. Removing the four disabled assertion
expansions must leave native object code unchanged.

The two identical forms of `PyErr_Format` use the checked fixed-arity
adapter for the type error. The proof follows the second type read and
the `tp_name` load, then requires a WP for this adapter. It leaves
the formatting and variadic calling convention to that service.
The value-error setter and the internal-call reporter are separate
service obligations.

The native checks exercise all 256 possible first bytes, zero length,
internal and trailing zeros, the short-allocation boundary, subclasses
whose length and bytes methods would fail, and the precedence of a
missing output over a type error.
