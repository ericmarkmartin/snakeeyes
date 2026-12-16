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
