# Allocation and release

[The memory contracts](../theories/Iris/Memory.v) distinguish the raw,
memory and object allocation domains. Each has malloc, calloc, realloc
and free. A block consists of the right to release it in the same
domain and ownership of its bytes. The [Caesium binding](../theories/CAPI/Memory.v)
uses actual heap ownership. A client can split off bytes, use them and
reassemble the block before freeing it. Allocating in the object domain
alone does not produce a Python object.

The Iris model includes a possible implementation of release rights
using a ghost map indexed by allocation identity. Each ticket records
the domain and extent. `ticket_separate` excludes two simultaneous
tickets for the same identity, including at zero extent. A resize can
move a ticket to a new identity or replace it in place. A successful
request of size zero yields a distinct live block with no accessible
payload under this contract. It still needs to be freed.

## Failure and initialization

[The pure rules](../theories/Runtime/Memory.v) compare the mathematical
request size against `PY_SSIZE_T_MAX`. In particular, a calloc product
cannot wrap to a smaller request. An oversized request returns NULL.
In-range requests can fail too. Failure leaves an existing block and its
release right intact. A zero-length resize never implicitly frees the
input on a null return. This rule allows allocation failure even when
the runtime tries to reserve one physical byte for a zero-size request.

The malloc contract makes no assertion about initial byte values.
A successful calloc gives exactly the requested number of zero bytes.
The two resize lemmas derive prefix preservation on shrink and extension
by an unspecified suffix on growth. Reallocating NULL has the malloc
contract. Freeing NULL has no effect.

## Clients and assumptions

The [client proofs](../examples/memory/Proof.v) include a resize that
returns the old pointer on failure, and a one-byte calloc followed by
a C load, conversion to int, free and return of the saved value. The
[wide-text copy](wide-text.md) release obligation follows from the
memory-domain free contract by `wide_copy_free`.

These are client proofs under a conforming allocator, including any
configured hooks. The caller runs in the existing single-thread profile
with an attached interpreter thread. No Python exception-state resource
is needed by these operations. The allocator binding must justify the
release tickets, fresh storage and byte contents. The callbacks inside
CPython's allocator implementation have not been verified.
