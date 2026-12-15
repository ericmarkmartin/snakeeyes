# Stateful UTF decoding

[Six Limited API clients](../examples/stateful/stateful.c) cover UTF-7,
UTF-8, UTF-16 and UTF-32 incremental decoding and the two final UTF-16 and
UTF-32 calls. The [runtime parser](../theories/Runtime/StatefulDecode.v)
computes decoded code points and a suffix of undecoded bytes. Surrogate
pairs, UTF-7 shifted runs, byte order and malformed sequences are explicit.

The [Iris contracts](../theories/Iris/StatefulDecode.v) distinguish an
absent count store from a store of zero. The [C binding](../theories/CAPI/StatefulDecode.v)
retains the original slot contents and tracks the two optional pointers.
The input buffer is counted in bytes and can contain embedded NULs.

- A non-null consumed pointer enables incremental decoding. The decoder
  defers an incomplete final character or a trailing UTF-7 shifted run.
  A null pointer requests final decoding.
- Byte order zero selects native order and detects a leading mark. On the
  little-endian target, an absent mark leaves the slot at zero and selects
  little endian. An explicit −1 or 1 selects little or big endian and
  retains the mark as input.
- The decoder can update byte order before an error. It can also store
  the consumed count before a final allocation fails.
- Under strict handling, a malformed sequence raises without updating
  the count. The proof requires evidence about the installed handler.
  A custom handler can replace the input on the exception. In that case
  a successful count can exceed the original input size.

The [client proofs](../examples/stateful/Proof.v) instantiate successful
prefix decoding and byte-order changes on failure. [Native tests](../examples/stateful/check_stateful.py)
exercise callback re-entry and slot contents. After building the theories,
run `nix develop -c python3 examples/stateful/crosscheck.py` to check the
parser against CPython on deterministic input prefixes and malformed bytes.
This compiles temporary Rocq examples for the text, undecoded suffix,
success or failure, and resulting order.
