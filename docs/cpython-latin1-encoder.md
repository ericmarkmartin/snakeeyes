# CPython’s one-byte Unicode encoder

The `latin1encoder` generator mode extracts `ucs1lib_utf8_encoder`
from the preprocessed `Objects/unicodeobject.c` of CPython 3.13.15.
This is the one-byte branch of the [UTF-8 cache writer](cpython-utf8-fill.md).
The data can include zero and every code point from U+0000 through
U+00FF. No such character needs an error handler.

## What a C caller gets

* `Latin1Api.wp_client_utf8_latin` and `wp_client_utf8_size_latin`
  supply the existing C API contracts for the generated wrappers
  given a representation protocol. Only a missing cache on the slow
  path needs the one-byte input and the 256-character limit. The
  protocol lends the actual header and source bytes. Its
  `writer_effect` accounts for an allocation error or the installation
  of the new cache in runtime state. The proof derives the encoding
  relation from the source.
* `Latin1Clients.wp_client_latin_repeat` starts with an empty cache
  and a physical one-byte row. A failed cache allocation returns
  null, writes `-1` if given a size slot and leaves the cache empty.
  On success the size is the encoded **byte count**. Calling the
  wrapper again with a null size argument returns the identical
  pointer. The read loan exposes the encoded bytes and trailing zero.
* `Latin1Roundtrip.wp_wide_to_latin_utf8` starts earlier, at a call to
  the generated `client_from_wide`. It covers valid one-byte values,
  at least one above 127, with 2 through 256 characters. These bounds
  select compact Latin-1 storage and bypass the singleton cache.
  Creation can fail before the size slot is touched. On success the
  proof derives the empty cache and input row from the newly built
  object and continues with both UTF-8 calls. The physical receipt
  retains the allocation, count, header fields, terminator and padding
  outside the cache and source loans. Allocation, type metadata and
  memory-error reporting still have separate premises.

## Extending the proof beyond the stack buffer

`Latin1SizedApi.wp_client_utf8_latin_sized` and
`wp_client_utf8_size_latin_sized` allow every input length whose
doubled reservation fits in `Py_ssize_t`. They use the same
`UTF8EncoderApi.encoder_protocol` as the small-input proof. Its
`encoder_either` lemma combines proofs for different representations
at the missing-cache branch.

`Latin1SizedRoundtrip.wp_wide_to_latin_utf8_sized` and
`Latin1SizedClients.wp_client_latin_sized_repeat` include the
[first growth of the writer](cpython-bytes-resize.md). The temporary
bytes object can fail to allocate. If created, its release
continuation becomes available before cache allocation failure is
reported, or after the second borrowed read on success. This lets
the runtime pass one resource through both failure points. Object
allocation and reference release require their own proofs.

## Encoder and bounds

`Latin1Bytes.latin_encoding` relates each one- or two-byte result to
the pure UTF-8 definition. `Latin1Loop` proves the generated loop reads
each input byte once, increments the cursor once per store, and leaves
any unused output space intact. The end pointer can be one past the
reservation. The source can be held fractionally.

The allocation request is twice the input length.
`Latin1Encoder.wp_ucs1lib_utf8_encoder` handles lengths through
`PY_SSIZE_T_MAX / 2` with an explicit space or failure contract.
`Latin1Buffer.latin_from_prepare` reduces the allocation to the
[writer's resize operation](cpython-bytes-writer.md) and its minimum
size update. For at most 256 characters, `wp_ucs1lib_utf8_small`
discharges the entire temporary writer path through the extracted
initialization, allocation, preparation and cleanup functions.
Even 256 copies of U+00FF fit exactly. The **cache** itself still
requires a separate memory allocation.

For a larger length than `PY_SSIZE_T_MAX / 2`,
`Latin1Size.wp_ucs1lib_utf8_overflow` proves the encoder reports a
memory error and returns null. This test precedes writer initialization.
The theorem leaves the original stack slot untouched. It does not
justify a subsequent cleanup of that uninitialized slot.

## Translation boundary

RefinedC rejects the nested post-increments in `data[i++]` and
`*p++ = ...`. The generator reads before incrementing the index, and
saves the old cursor before incrementing and writing through that
saved pointer. It also names the anonymous writer struct and removes
one disabled assertion. It checks each substitution count, signatures
and layout, and compares optimized native object code for both
forms with the inline function exposed. The original body is preserved
in the generated file. These checks are specific to the pinned target.

RefinedC represents plain `char` stores as unsigned bytes. The source
casts remain in place. The generator checks that casting through
`char` preserves the representation of all 256 possible byte values
on the target. The proof observes the stored bytes and makes no
assumption about arithmetic on negative `char` values.
