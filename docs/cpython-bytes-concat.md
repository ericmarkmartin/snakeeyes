# Bytes concatenation

The `bytesconcat` generator extracts `bytes_concat`, `PyBytes_Concat`
and `Py_TYPE` from CPython 3.13.15's preprocessed `Objects/bytesobject.c`.
It checks the function types against that unit and the projected
declarations. The `Py_buffer` fields and `tp_name` offsets use the
same pinned x86-64 layout checks as
[bytearray concatenation](cpython-bytearray-concat.md).

The three `Py_CLEAR` expansions and one `Py_SETREF` expansion declare
eight temporary variables. The generator makes `__typeof__(*pv)`
explicit as `PyObject *` and gives the three pairs of block-local
`Py_CLEAR` names distinct suffixes for RefinedC. It checks the exact
source and compares compiled native code before and after those
changes. Both error sites use a checked four-pointer adapter for
`PyErr_Format` and an external format literal. Calling that adapter
requires a separate contract for formatting and setting the exception.
The proof concerns the generated Caesium evaluation order. The native
comparison provides a regression check on this target.

## The caller's slot

`BytesConcatFrame` records separately the address of the caller's
slot, the object stored in it and the temporaries for each update.
`BytesConcatTemps` proves the indirect save and replacement steps.
`BytesConcatClear.wps_bc_clear` checks all three expansions, including
the path where a failing resize has already set the pointer to NULL.
When the saved object is present, the cleared slot is available to the
release continuation before `Py_DECREF` runs.

`BytesConcatNull.wp_client_concat_missing` and
`wp_client_concat_del_missing` link the two generated C clients when
either operand is absent. If the slot starts empty, `PyBytes_Concat`
does nothing. If only the right operand is NULL, it clears the slot
and releases the old reference. [The consuming wrapper](cpython-append.md)
also calls `Py_XDECREF` on the right operand, including when both
arguments are absent. These proofs preserve a pre-existing exception
and use `Runtime.StringMutation.append` for the precise order of
effects. They require physical count access and a continuation for a
last-reference deallocation. They call the extracted decrement and
checked immortal-bit bodies without any buffer or allocator assumption.

## Shared references and subtypes

`BytesConcatDispatch.wp_bc_dispatch` executes the actual signed
eight-byte `Py_REFCNT` load and compares it with one. When the count
is shared or immortal the right-hand side of the conjunction is
skipped. Otherwise `BytesConcatGuard.bc_known_type` derives the
`Py_IS_TYPE` test from object and type observations. Only count one
and an exact type reach in-place resizing.

`BytesConcatCopied.wp_client_concat_copied` links the generated C
client through `PyBytes_Concat` to the extracted `bytes_concat` for
every other case. Its premises describe the individual buffer,
allocation, error and cleanup operations. In particular, the caller
can temporarily give the slot to the buffer callbacks. `bc_replace`
takes the object *then* in the slot after `bytes_concat` returns.
`Py_SETREF` publishes the returned value before releasing that saved
object. `bc_counted_replace` supplies the actual count decrement from
a release continuation.

The `bytes_concat` proof shares the two `PyObject_GetBuffer` operations,
the -1 length sentinels, the diagnostic and the release protocol with
the bytearray implementation. A failed acquisition must provide the
descriptor state that CPython tests at cleanup. In particular, a
failed exporter cannot be assumed to leave the sentinel intact unless
its own contract says so. Release of the first buffer can affect the
second descriptor. The proof tests its length again after that call.

The two empty-buffer checks are ordered. If the left length is zero
and the right operand has exact type bytes, the result is a new
reference to the right operand. Otherwise CPython checks the reverse
case. The proofs include `_Py_NewRef` and `Py_INCREF` for those paths.
The remaining cases check the sum against `PY_SSIZE_T_MAX` and call
`PyBytes_FromStringAndSize(NULL, size)` if it fits. `ConcatCopy` checks
the same sequence of two modeled `memcpy` calls for bytes and
bytearrays. The bytes destination uses two separate evaluations of
the extracted `PyBytes_AS_STRING`. The caller supplies readable
fractional source spans, which may alias each other. Both transfers
leave the terminator outside the copied range.

`BytesConcatNew.bc_request_new` connects the positive-size operation
to the constructor, including its additional header and terminator
overflow check. It reuses the object allocator contract, type count,
tracer and exception services from bytes construction. Requests for
one through six bytes retain the constructor's additional full-record
bounds requirement. `wp_PyBytes_FromStringAndSize_canonical` captures
the public constructor's explicit NULL return even if an internal
helper used another null representation. This matters when the
client owns a slot containing a canonical pointer value.

`BytesConcatSingleton.bc_request_empty` covers two empty exporters
when neither shortcut applies. The constructor returns the static
empty bytes object. Both copies have size zero and require valid
addresses, with no write access to any singleton byte.

## A caller concatenating a bytes object with itself

`BytesConcatReserve.wp_client_concat_reserved` links
`client_concat(&p, p)` with a separate caller-held reference to the
same nonempty object. The two roots imply a physical count greater
than one even with no incoming object edges. `SharedCounts` loans the
low and upper words for the dispatch and then restores both so the
buffer calls can change the count.

The two `PyObject_GetBuffer` calls execute the bytes slot,
`PyBuffer_FillInfo` and the actual increment operations. Each export
owns a distinct descriptor and temporary root. `ConcatExport` lends
the two source spans by splitting one fractional permission. The
two `PyBuffer_Release` calls retire the tickets, then `Py_SETREF`
installs the result and drops one more root. The caller's other root
protects the original bytes through all three decrements, so the
proof needs no deallocator behavior or global no-callback assumption.

Success produces a private count-one bytes row and the concatenated
contents including any embedded NUL bytes. `FreshHeader` separates
its numeric address from every live row using the upper word of
the reference count. Allocation failure clears the slot and leaves
the pending exception produced by the preallocated MemoryError
reserve. Both outcomes restore the original input bytes and a live
root. The result is still private, outside the modeled input heap.

`bc_self_dispatch` supplies the constructor through the object-domain
allocator table and its malloc callback for output sizes of at least
seven bytes. The main theorem accepts smaller positive outputs with
the explicit full-record bound described above. The reserved path
requires space for the header and NUL in the signed limit. It uses
the existing reserve and initialization hypotheses, including tracing
disabled and a clear initial exception. The more general constructor
rule separately covers the size-error branch.

The native checks in `examples/string_mutation` exercise both wrappers
with shared source spans and the empty shortcuts, two empty non-exact
operands and a bytes subtype whose finalizer observes the slot on
success, failure and cleanup.

## A single reference to exact bytes

`BytesAppend.wp_PyBytes_Concat_in_place` proves the remaining branch
of `PyBytes_Concat`. It accepts the right-hand buffer operation as a
continuation. The type and count guard apply before that call. On
success, the proof loads the *current* object from the caller's slot,
reads its length, checks the signed sum and passes the slot address to
`_PyBytes_Resize`. On successful resize, it reloads both the destination
and the source span, executes the modeled `memcpy` on the tail and
releases the export. The address calculation reuses
`ConcatCopy.read_concat_offset` with the saved left length.

An acquisition error reads the current operand types, calls the
diagnostic adapter and clears the slot. Overflow calls
`PyErr_NoMemory`. Overflow and a negative resize result both release
the export *before* clearing the slot. Each clear consults the pointer
present after the last callback. This ordering lets a caller provide
reentrant services. The general theorem asks for the size observation,
buffer operations, resize and diagnostic continuations at the points
where the body uses them.

### An exact destination and a separate bytes export

`BytesAppendReserve.wp_client_concat_private` verifies the generated
`client_concat` with two nonempty payloads whose total fits a signed
size. The caller supplies a private destination with its original
allocator token and a rooted bytes exporter with readable source
bytes. The proof uses the extracted type, count and size functions,
the real simple-buffer acquisition and release path, and
[the unique resize implementation](cpython-bytes-realloc.md).
The reallocation may move the object. Success gives the concatenation,
a new NUL, count one and an unset hash. The slot cannot point at any
live input row. Failure gives a NULL slot and the reserve's recovered
exception state. Both outcomes restore the right-hand source fraction,
its reference and its heap.

The allocator table, canonical NULL convention, buffer and destructor
entries and disabled-tracing reserve are explicit premises. The signed
sum check precedes the allocation-size check. A successful allocation
also fits its 33 bytes of overhead in the signed bound. The
`bytes_bounds` premise on the result follows from a payload length of
at least seven. Smaller records need the separate 40-byte layout
guarantee described in the resize notes.

`BytesAppendEmpty.wp_PyBytes_Concat_unchanged` checks the zero-length
right export through the resize fast path. The original trailing NUL
witnesses a valid address for the zero-byte copy. The pointer and
record are unchanged. `BytesAppendOverflow.wp_PyBytes_Concat_too_large`
handles the signed-sum guard before allocation. It raises with the
reserve, releases the right export, clears the slot and dispatches
the final private decrement through the object's free slot. Both
theorems accept the reusable exporter premise `ip_input`.
`BytesAppendInput.ip_get_bytes` supplies it for a rooted bytes object.

### The consuming caller

`BytesConsumeGrow.wp_client_concat_del_private` composes the same
resize proof with the generated `client_concat_del` and extracted
`PyBytes_ConcatAndDel` and `Py_XDECREF`. The caller transfers one
right reference in addition to the root in the input heap. That root
keeps the right operand live through both decrements, one for the
buffer export and one for the wrapper. The wrapper consumes its
reference on both success and allocation failure. `BytesConsumeEmpty`
checks both generated clients on a zero-length right export with no
allocator or error-service premise.

The pinned native tests use fresh two-byte and nine-byte left operands
and exact right operands including empty bytes, embedded NULs and a
32 KiB input. They check the result and the right-hand reference
count. A rejected non-buffer operand also exercises error cleanup in
both native wrappers.
