# Wide-character and UCS4 transfers

The five operations in `examples/wide_text` target Linux with a 32-bit
signed `wchar_t`. The native compiler checks that assumption with a static
assertion. For RefinedC the client resolves Cerberus's symbolic
`__cerbty_wchar_t` to `int`. The semantics count one word per code point
on this ABI. Lone surrogates survive a round trip, and adjacent surrogate
code points remain separate. The UTF-16 behavior of a 16-bit `wchar_t`
would need a different encoding and index calculation.

## Caller-owned buffers

* `PyUnicode_FromWideChar` accepts an explicit length or a terminated prefix
  with length `-1`. Explicit lengths preserve embedded zeros. A null pointer
  is valid for zero characters. Values outside the Unicode range raise.
* `PyUnicode_AsWideChar` reports the required capacity including the
  terminator when the destination is null. With storage it returns the
  number of code points copied, excluding the terminator, and writes a
  terminator only if space remains. The caller supplies a nonnegative
  capacity for an actual destination.
* `PyUnicode_AsUCS4` requires a known string. Its success result is the
  supplied pointer. If the output is too short and the caller requested
  termination, it writes zero in the first word whenever that word fits.

The binding records the exact prefix of words written and preserves the
remaining bytes, including any uninitialized bytes. `query_then_copy` proves
that the capacity returned by the wide-character query suffices for the
complete terminated result.

## Allocated copies and release

`PyUnicode_AsUCS4Copy` and `PyUnicode_AsWideCharString` return an owned copy
with an extra zero word. The wide-string variant rejects an embedded zero
if the caller omitted the size slot. The model includes the allocation
and internal cleanup on this path. On error a supplied size slot has its
layout but its contents are unspecified.

The Iris `owned` argument is the entire allocation. In Caesium it combines
a deallocation token indexed by the pointer and byte count with exclusive
points-to ownership of all words. `release_spec` consumes this resource.
`free_consumer` derives the specialized `PyMem_Free` rule from any rule
accepting that token and the matching storage. An allocator integration
must instantiate the token with the Python memory domain's deallocation
permission. This example does not verify the allocator implementation or
grant permission to free borrowed Python buffers.

`wp_first` verifies a generated C client that checks for null, reads the
first word, rejoins the full buffer, passes it to `PyMem_Free` and returns
the saved character. `wp_first_value` yields zero for an empty string and
`UINT32_MAX` on allocation failure. The native checks cover truncation,
untouched suffixes, invalid values, embedded zeros and surrogate data.

[CPython UCS4 transfer](cpython-ucs4.md) derives both UCS4 contracts
from the translated exports and their shared worker. Its client proof
also links the allocation and release calls to CPython's PyMem dispatch.

[CPython wide character exports](cpython-widechar.md) proves the caller
buffer and allocated copy contracts. Its linked proofs cover a query
followed by a copy and the allocation cleanup on embedded zero.

[CPython wide character input](cpython-fromwide.md) links the constructor
and proves a round trip through query and copy using the actual
allocated object. It distinguishes the signed-load translation from the
checked unsigned-load specialization for negative input units.
