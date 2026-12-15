# Buffer layout and address calculation

[BufferLayout](../theories/Runtime/BufferLayout.v) describes the logical
array using byte counts, item width, dimension count and optional vectors
of extents, strides and suboffsets. The scalar case has no arrays. The
[shared Iris rules](../theories/Iris/BufferLayout.v) take an interpretation
of the view, integer arrays and pointer traversal. They require no object
address model or reference counting policy.

## Layout

- `PyBuffer_FillContiguousStrides` computes the strides for a new packed
  array. Only F selects Fortran order. `fill_allowed` checks every signed
  product in iteration order. A zero extent later in the loop cannot
  excuse an earlier overflow. The caller gets full write permissions back
  for the resulting vector.
- `PyBuffer_IsContiguous` implements the pinned C, F and A tests. Unknown
  order codes yield false. A supplied suboffset vector rules out contiguity
  even when all entries are negative or the length is zero. In a direct
  view an empty axis permits either order and the stride of a singleton
  axis is irrelevant. Missing strides imply C order. `packed_test` proves
  that a valid array built with either packing passes the A test.
- `PyBuffer_GetPointer` takes one valid index for each axis and requires
  explicit strides for nonscalars. Each stride product must fit in
  `Py_ssize_t`. A nonnegative suboffset requires a pointer load after the
  stride step. The suboffset is added to that loaded pointer. There is
  no assumption that the full traversal fits in one allocation.

The [Caesium binding](../theories/CAPI/BufferLayout.v) uses an 80-byte
`Py_buffer` on this target. The generated layout and the native headers
are checked independently. An inline shape or stride can point to the
view's own length or item width. `geometry_fields` owns those cells once.
The contracts accept ASCII order codes, so their interpretation agrees
for signed and unsigned plain chars.

The [C proof](../examples/buffer_layout/Proof.v) follows the generated
call, cast and unsigned-byte load in `client_read`. Permission to traverse
the path and permission to read the final byte are separate.
`wp_reversed` specializes this to a three-row array with negative row
stride. Index (1, 2) lands two bytes before the starting address.
[Export lifetimes](buffer-exports.md) are independent of these obligations.

## Size from a format

[BufferFormat](../theories/Runtime/BufferFormat.v) follows
`PyBuffer_SizeFromFormat` in CPython 3.13.15, Objects/abstract.c.
It looks up `struct.calcsize`, decodes a UTF-8 string, calls the
retrieved object, converts the integer payload and releases every
acquired temporary in order. Each callback can change the runtime
state. A replacement function can return a negative integer, even
`-1` with a clear indicator. `format_negative_one` proves the precise
success encoding. Nonintegers and overflow use the ordinary signed
conversion failures.

[Native tests](../examples/buffer_layout/check_buffer_layout.py) exercise
2,046 combinations of shape, item width and packing order, negative
strides, pointer indirection, scalars, invalid formats and replacement
callbacks. The layout helpers are client contracts. Their CPython
implementations remain to be verified.
