# CPython UCS4 transfer

[UCS4Api](../implementations/cpython/UCS4Api.v) and
[UCS4CopyApi](../implementations/cpython/UCS4CopyApi.v) derive the existing
[WideText contracts](wide-text.md) for `PyUnicode_AsUCS4` and
`PyUnicode_AsUCS4Copy`. They use the CPython 3.13.15 exports and the
static `as_ucs4` worker in `Objects/unicodeobject.c`.

## Buffer behavior

The [exported guard](../implementations/cpython/UCS4Entry.v) reports a
bad internal call on a null destination or negative capacity before
reading the receiver. A valid caller supplies writable space for at
least the stated number of four-byte words. Any nonzero signed
`copy_null` flag requests a terminator.

[UCS4Header](../implementations/cpython/UCS4Header.v) reads the kind,
data pointer and signed length. The worker uses the requested word
count in the capacity comparison. A short buffer triggers the diagnostic
first. [UCS4Short](../implementations/cpython/UCS4Short.v) proves that
the first word becomes zero exactly when the flag is nonzero and
capacity is positive. The proof restores the receiver loan before
reporting the error and keeps exclusive ownership of the output
across the call. On success the returned pointer is the destination.
[UCS4Room](../implementations/cpython/UCS4Room.v) preserves every
untouched byte on both paths, including uninitialized spare space.

The allocating export calls the worker with a null destination, zero
capacity and flag one. [UCS4Request](../implementations/cpython/UCS4Request.v)
checks the expanded `PyMem_New` guard against `PY_SSIZE_T_MAX / 4`.
Oversized requests skip the allocator. For other requests `PyMem_Malloc`
receives exactly four times the number of requested words. Both overflow
and allocation failure call `PyErr_NoMemory` and then return null.
The success result carries the complete initialized allocation and a
matching `MemDomain` free ticket, including the trailing zero.

## Reading the payload

The representation loan in [UCS4Worker](../implementations/cpython/UCS4Worker.v)
includes the length cell, projected state byte and data fields needed by
the compact or indirect data accessor. Its strict bound
`character_count s < max_int i64` justifies the signed increment when
termination is requested. CPython performs its separate byte-size check
after this increment.

[UCS4Input](../implementations/cpython/UCS4Input.v) requires a fractional
read share of the aligned payload, elements fitting the selected width,
canonical integer bytes and a zero terminator. The terminator may have
any valid zero encoding. It witnesses allocation liveness during pointer
comparisons, even for an empty string. The worker never copies it.
Canonical payload encodings matter because integer casts propagate
Caesium byte provenance and the public postcondition specifies exact
output bytes. Embedded zeroes and lone surrogates are ordinary payload
elements.

* For one- and two-byte inputs, the worker computes the pointer
  difference in source elements and rounds it down to a multiple of
  four. [UCS4Step](../implementations/cpython/UCS4Step.v) and
  [UCS4Loop](../implementations/cpython/UCS4Loop.v) cover both unrolled
  loops and both scalar remainders. The lookup equalities in
  [UCS4Branch](../implementations/cpython/UCS4Branch.v) connect the
  shared proof to each generated basic block.
* The four-byte path executes the separate
  [Caesium memcpy model](../implementations/cpython/MemCopyModel.v).
  Destination bounds justify the unsigned byte-count product.
  The three width tags exclude the unreachable arm.
* [UCS4Tail](../implementations/cpython/UCS4Tail.v) writes the optional
  zero only after all payload elements have been transferred.

## Linked clients and boundaries

[UCS4Clients](../implementations/cpython/UCS4Clients.v) links both
forwarders and the [generated first-word client](../examples/wide_text/wide_text.c).
The latter reads the first word on success, including the zero of an
empty string, and frees the complete allocation. Both memory operations
use the verified CPython allocator dispatch with the same table.
The allocator callbacks, table invariant and alignment guarantee remain
premises. Successful allocation can update the abstract runtime through
`ucs_commit`. A profile with an unchanged runtime can use
`ucs_commit_same`. Failure requires a `PyErr_NoMemory` service.

[UCS4Roundtrip](../implementations/cpython/UCS4Roundtrip.v) sequences the
generated stateful UTF-8 and UCS4 clients on ASCII inputs of at least two
bytes. The first call uses the verified object allocator dispatch,
`PyUnicode_New` initialization and ASCII scanner. Its successful result
supplies the complete read loan for the second call. The caller retains
the object ticket, counts, type evidence and padding. This result
assumes the scanner's [address bounds](cpython-unicode.md), the
constructor services and a sufficiently large output buffer.

The `ucs4` [generator mode](../scripts/generate-cpython-runtime) checks
the C signatures, widths, kind tags and state layout. It retains the
preprocessed functions for comparison. The two macro expansions use
distinct local names. In the scalar arms a store with post-increments
is split into the store followed by separate cursor increments. The
kind bit-field uses the same verified projected accessor as
`PyUnicode_ReadChar`. Each adaptation checks its source pattern and
compares optimized native object code with the corresponding inline
form. These target checks supplement the proofs of the translated bodies.

Both diagnostics load `PyExc_SystemError`. The invalid-output path
executes the translated `_PyErr_BadInternalCall` and thread accessor
with the filename `Objects/unicodeobject.c` and line 2536. The short
case reaches a checked fixed-arity adapter to `PyErr_Format` with
`string is longer than the buffer` and no extra arguments. Literal
addresses, the thread and exception-symbol loans and both formatting
effects are explicit obligations. The adapter checks do not establish
general variadic-call semantics.

The [native tests](../examples/wide_text/check_wide_text.py) cover all
four possible remainders following one and two complete groups, all
three widths, noncanonical flags, short outputs, embedded zeroes,
surrogates and invalid targets.
