# Bytearray conversion and concatenation

`ByteArrayConcatCode.v` comes from `Objects/bytearrayobject.c` in the pinned
CPython 3.13.15 build. The `bytearrayconcat` generator checks the signatures
and field layouts against the preprocessed C, including `Py_buffer`,
`PyByteArrayObject`, and the type name. The generated review comment retains
the two source bodies and `Py_TYPE`.

## Constructor dispatch

`ByteArrayFromObject.wp_PyByteArray_FromObject` executes the exported
`PyByteArray_FromObject` and passes the global type address and original
argument to `PyObject_CallOneArg`. The constructor can run Python or C code.
`wp_counted_from_object` connects `client_bytearray_from` in
`examples/representation` to the extracted wrapper, counted one-argument
dispatcher and its vectorcall model. It retains the existing table access,
callback and fallback premises. The result and effects are those of the
actual constructor call in that model. This proves no unconditional claim
that the constructor will consume a buffer or produce a fresh instance.

## Two live exports

`ByteArrayConcat.wp_PyByteArray_Concat` and `wp_client_array_concat` verify
the CPython body and the generated `examples/string_mutation` wrapper. The
parameter `ac_protocol` is a collection of obligations for the calls made by
that body. It receives two distinct stack descriptors with their `len`
fields set to −1. The following obligations are specific to each path.

* The first request uses `PyObject_GetBuffer(a, &va, 0)`. Only a zero
  status leads to a request on `b`. The second call receives the state
  returned by the first exporter.
* On either failure the proof reads both type names via the extracted
  `Py_TYPE` and `tp_name`. `ac_diagnostic` supplies fractional reads of the
  exception class, names and exact format literal, and a call proof for a
  four-pointer adapter to `PyErr_Format`. The right type name comes first.
  The generator checks this unique use and compares native object code
  with the inline adapter at `-O2`. General variadic semantics and the
  replacement of the pending exporter error remain external. RefinedC
  warns about the two `Py_TYPE` calls in the same argument list. Both
  are proved read-only here. The WP follows the generated evaluation order.
* On success the caller supplies the current nonnegative lengths.
  `ByteArrayConcatSum` proves that the signed subtraction from
  `PY_SSIZE_T_MAX` and the guarded addition are safe. Overflow reaches
  `PyErr_NoMemory` directly. Equality with the maximum still reaches
  `PyByteArray_FromStringAndSize(NULL, size)`.
* A failed allocation can return either Caesium representation of NULL.
  A successful allocation supplies the private row described in
  [the constructor proof](cpython-bytearray-new.md). Two empty inputs skip
  copying. Otherwise the proof executes both calls to the bytewise
  [memcpy model](../implementations/cpython/MemCopyModel.v), preserving the
  terminator and the two source permissions. Source fractions may alias.
  Even an empty span must have a valid address on the path that calls
  `memcpy`. The constructor must return the two spans with the original
  lengths, while their contents are read after allocation.
* The proof tests the left descriptor and then the right. Each test reads
  the current length. A value other than −1 requires a release proof,
  even when acquisition failed. A failure contract that only returns
  uninitialized descriptor storage cannot justify this read. This is why
  `ac_close` explicitly requires either the preserved sentinel or a
  releasable view. The first release returns the resources for the
  second test, accounting for intervening callback effects.

The proof leaves the exporter, constructor, OOM handler, variadic adapter
and release calls as separate obligations on their respective paths.
`ByteArrayConcatOutput` produces an initialized row containing exactly the
concatenated byte sequences before the callbacks release either export.

## Known bytearrays and self-concatenation

`ByteArrayConcatLinked.wp_array_concat_pair` specializes the generated
caller to two rooted bytearray exporters. `wp_array_self_concat` uses
one input handle, one root and one source fraction. The source fraction
is split for the two simultaneous reads and recombined on return. Two
independent descriptor addresses still enter the active registry. The
first release returns the pin before the second release needs it.

The concrete instantiation uses the [counted buffer runtime](cpython-bytearray.md)
for both `PyObject_GetBuffer` and `PyBuffer_Release`, including the actual
slots and `PyBuffer_FillInfo`. Both zero-flag acquisitions succeed. These
proofs need no formatting service and no finalizer for either input.
`ac_state` holds the input reference counts, export table, slot data, and
format string. The separate reserve heap owns the pending exception
indicator, which these pinned release paths leave untouched. The
caller supplies backing storage permissions for each input, including
a valid address for an empty view.

The constructor side uses the checked allocator tables, the zero final
word restriction from [the bytearray allocation proof](cpython-bytearray-new.md),
and the actual `PyErr_NoMemory` recovery path. The same copy function and
OOM handler serve both CPython bodies. Both outcomes restore the input
owners and bytes. Success returns a private count-one bytearray with its
allocation tickets, exact concatenation and trailing NUL when nonempty.
The caller can publish or free this allocation separately. Failure
returns NULL and the reserve state with the selected exception pending.

The native Stable ABI test in `examples/string_mutation` checks aliased
inputs, either side empty, embedded zeros, resize after release, skipped
second callbacks, replacement of an exporter error and effects on the
left input. The known-array theorems cover the built-in slots. Custom
exporters must satisfy the more general callback obligations above.

## Failure during export

`BufferSelected.wp_get_missing` proves the actual no-slot path in
`PyObject_GetBuffer` for legal flags. It returns −1 without touching the
descriptor. Its one-name format call is a checked external adapter.
`ByteArrayConcatFailure.wp_array_concat_left_failure` then handles the
outer two-name error, never asks the second exporter, and never releases
either descriptor. `ByteArrayConcatRight.wp_array_concat_right_failure`
instead issues a real export on the rooted left input, handles a failed
right acquisition and releases only the left. Both proofs cover missing
slots and failing slots that preserve `len == -1`. A custom failing slot
returns its own postcondition, so a mutation of the first buffer can
survive a later exception. Whether a formatter replaced or preserved an
earlier exception is part of its adapter contract.

## A reentrant C exporter

`ByteArrayConcatReentry.wp_array_concat_reentrant` links the generated
`client_array_concat` to a second generated C function,
`client_rewrite_buffer` in `examples/string_mutation`. The right operand
is a forwarding object whose `bf_getbuffer` slot runs while the first
export is active. The slot follows a borrowed pointer to that same
nonempty bytearray, writes 65 through CPython's `PyByteArray_AsString`
and calls `PyObject_GetBuffer` again on the target. The two descriptors
have the same storage and owner. Each copy sees the changed first byte,
and both releases visit the target. The caller keeps one root for the
bytearray. Its mutation survives a failure of the result constructor.

The theorem assumes the proxy field, its slot registration, the rooted
bytearray and full writable ownership of its current contents. It uses
the allocation services described above. `RewriteSlot.v` checks the
generated layout of the proxy with a 16-byte header followed by one
pointer. The Limited API test adapter sets up this proxy with
`PyType_FromSpec` and `PyType_GenericAlloc` and clears its borrowed
pointer before releasing the proxy. These setup and teardown steps
remain outside the proof. A separate native check keeps both views open
together, compares their owners, addresses and lengths and reads the
changed byte through the *first* view.

## A reusable API instance

`ByteArrayConcatApi.wp_array_concat_api` derives the shared
`CAPI.StringMutation.concat_api` contract for the CPython entry point.
`wp_client_array_concat_api` applies the existing client proof to this
instance. Both argument positions independently accept either the
target or its proxy. The native test covers all four combinations.
`ByteArrayConcatChoices` keeps the full write permission through both
acquisitions and divides it between the two copies afterwards.

The instance keeps one rooted nonempty target and a borrowed proxy in
its runtime. The target's tail stays fixed. Its first byte and the
memory-error reserve can change. Each successful return adds a fresh
logical name and its bytes to an Iris ghost map. `ac_private_row`
connects the exclusive fragment for that name to the physical count-one
object and its allocation tickets. A result is a privately owned row,
outside the two admissible input handles. Releasing it retires its
logical name so later calls can reuse the C address safely.

The contract requires no bound on the sum before the call. Success
recovers the signed length bound from the stored CPython size word.
Failure publishes no object and identifies the selected memory error.
The model records the writes before allocation in either case. It
specializes the mutation interface to this operation and private
result release. It makes no claims about unrelated mutation operations.

## Keeping an earlier snapshot

`client_array_history` in `examples/string_mutation` takes two copies.
It first concatenates the target with itself. It keeps that result
during a second concatenation with the proxy. On success the client
drops the second result and returns the first. When the second call
fails it drops the first under the new pending error. A first-call
failure returns immediately.

`History.v` follows the generated C control flow. `HistoryEffect.v`
and `Proof.wp_array_history` use only the two API contracts and the
right to test an owned result for NULL. The client takes two receiver
permissions for the target, one for each argument to the first call.
They are freely reusable under `ac_operand`. The logical history
records the two calls and the effects of releasing the discarded
object, including any cleanup under an exception.

`ByteArrayHistory.wp_array_history_linked` supplies those contracts
from the CPython proofs. `ByteArrayConcatDrop.wp_ac_release` discharges
`decref_spec` for NULL and private results using the actual public
wrapper, count-one path, bytearray destructor and both frees. The
reserve lends its tracer field even while an error is pending. Given
initial bytes `b :: tail`, the linked proof gives the following outcomes.

* Success returns a count-one allocation containing two copies of
  `b :: tail`. Its numeric address differs from every live input row.
  The original bytearray now contains `65 :: tail`.
* On the first allocation failure the original input is unchanged.
  On failure after the callback, the mutation remains visible. Both
  paths restore the array class inventory and leave the memory error
  selected by the reserve. Neither retains a private copy.

The generated test runs the proxy case on several nonempty inputs and
mutates both the returned copy and the original afterwards. It also
runs a Python exporter that raises during the second acquisition to
check cleanup with a pending `TypeError`. The linked theorem uses the
verified forwarding C slot, whose two acquisitions succeed. The
Python exporter case exercises the generic client path natively.
