# Borrowing a string buffer

The four C entry points in `examples/string_buffers` return pointers to
storage managed by Python. The contracts track a buffer identity and the
contents independently. The Caesium binding interprets the identity as an
address. A read loan contains a fraction of the actual bytes, including
the trailing zero. Returning that fraction recovers the runtime resource,
so the pointer cannot remain in use across an arbitrary call that might
invalidate it.

| Operation | Behavior captured by the contracts |
| --- | --- |
| `PyBytes_AsString` | Borrow a terminated view of a bytes object. A wrong type returns null and sets an exception. |
| `PyBytes_AsStringAndSize` | Write the pointer before checking for an embedded NUL. With a size slot all bytes count. Without one, an embedded NUL raises, but the pointer slot was already written. |
| `PyByteArray_AsString` | Require a bytearray with known initialized contents. A shared view supports reads. A separate exclusive contract permits a fixed-length write to a nonempty bytearray. |
| `PyUnicode_AsUTF8AndSize` | Borrow the cached UTF-8 representation, creating it if needed. An uncached surrogate raises under strict handling. On failure a supplied size slot receives `-1`. The byte count excludes the terminator. |

The write loan requires returning storage of the same length with the
terminator intact. Its continuation updates the logical bytearray and
restores the exclusive permission. A concrete runtime must justify this
permission against any other aliases or exports. The bytes-object contract
covers initialized, read-only contents. It does not grant a constructor's
right to fill a newly allocated, uninitialized bytes object.

Three generated clients exercise these obligations. `wp_first` reads a byte
through the returned pointer and proves a zero result even on an empty
array. `wp_zero_first` proves a C store changes just the first byte.
`wp_utf8_size` reads the local length on both success and failure.
`run_cached_utf8` proves that a second call at the resulting world returns
the same buffer and data. The [codec rules](codecs.md) explain why this
can include a replacement cached under a previous handler. The code
never frees borrowed storage.

The [CPython implementation proof](cpython-utf8-view.md) connects both
UTF-8 clients to the actual pointer and size reads, including the inline
ASCII payload produced by the stateful decoder.

The [CPython bytes-view proof](cpython-bytes-view.md) links both bytes
clients and the generated `client_copy_first` example. The latter
loads a byte from a temporary bytes object and releases the object
before returning. Its API proof covers the empty buffer's terminator.
The fresh-allocation proof follows the C implementation through the
last reference and the allocator's free callback.

The [CPython bytearray proof](cpython-bytearray.md) follows
`PyByteArray_AsString` through its inline helper. It proves the
generated first-byte read and overwrite on concrete memory and
tracks active exports through the get and release hooks.

## Copying and accessing a bytearray

`client_array_first` constructs a bytearray from a sized input,
reads its first unsigned byte through `client_first` and releases the
new reference. The empty case reads the zero terminator. Construction
failure returns `-1` with the exception still pending.

`client_array_zero` returns the new reference and calls
`client_zero_first` only for nonempty input. Its API proof preserves
the caller's source and proves the model's in-place update at a stable
address. Empty input requires no write permission on the shared zero
byte. Both API proofs use a temporary loan from the returned owner.

The tests exercise every leading byte, empty and truncated copies,
embedded zeros and both signed boundaries. They check that a returned
array can grow without changing the input. The
[implementation notes](cpython-bytearray-new.md) describe the
constructor's allocation and cleanup requirements.
