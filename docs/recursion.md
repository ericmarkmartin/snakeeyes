# Recursion guards

[The runtime model](../theories/Runtime/Recursion.v) tracks the Python
recursion limit, Python frame depth and remaining C entries separately.
On the ordinary Linux CPython 3.13.15 GIL path, the fast check tests the
old C count before decrementing. A count of zero still admits one call.
A negative count triggers the slow path. On failure it restores the
counter and raises an exception. The public C expression uses logical
AND, so the failure status here is 1 even though the slow path returns
−1. The generic contract records only success or an exception.

The model assumes ordinary execution outside overflow recovery, no
`USE_STACKCHECK`, valid counters, and a UTF-8 diagnostic suffix. The
limit setter is specified for a new limit above the current Python
depth. It preserves depth and the C counter. These conditions exclude
the fatal path used when even overflow recovery runs out of stack.

## Leaving a guard

[The Iris rules](../theories/Iris/Recursion.v) grant a leave permission
on a successful entry. The guard at the current C depth is required to
leave. The concrete `outstanding` map records each permission under its
remaining count. Its authoritative part rules out leaving a deeper
guard outstanding while resuming a shallower one. The rule returns
the pending exception unchanged, which also permits cleanup during
error propagation. A caller can discard affine resources, so proofs
of balanced use additionally check the final depth.

## Representation cycles

`Py_ReprEnter` detects identity in a private list of objects currently
being rendered. A match returns 1 and grants no leave permission.
Errors return −1. A zero result grants permission to leave. It usually
also records the object, but a missing thread dictionary can produce
zero without recording it. Only a recorded entry guarantees that an
immediate second entry detects a cycle. The model assumes nested use
and a private, well-formed thread dictionary without interfering keys.
The leave operation restores pending errors even if removal fails
silently. `repr_balanced` requires successful removal to recover the
original active list.

[The C clients](../examples/recursion/Proof.v) prove both guard patterns.
`wp_call_guard` restores the C budget and `wp_repr_guard` propagates the
original ternary status. Both leave only on zero.
[Native tests](../examples/recursion/check_recursion.py) exercise the
failure boundary in one C frame, compare equal but distinct objects,
track the temporary list reference, and check exception preservation.
