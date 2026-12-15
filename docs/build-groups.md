# Constructing a group of Python values

A [job](../theories/Iris/BuildJob.v) represents the work needed for one
value in a format. It has a runtime relation, a binding and a description
of the resources that come back to the caller. Preparing it can consume
a linear resource. For example, an `N` job takes one strong reference.
A successful job supplies exactly one such reference to its consumer.
The consumer can be the caller, a container or the cleanup code.

A prepared job must work in the world where it actually runs. An earlier
callback can have mutated that world or raised an exception. The
`callback` rule therefore takes a proof for each possible starting world.
The caller can use an invariant to restrict those worlds.

## List and tuple construction

The [sequence worker](../theories/Runtime/BuildGroup.v) requests storage
for the full number of units, processes the units from left to right and
stores each successful result. Its [Iris proof](../theories/Iris/BuildGroup.v)
indexes the private storage by the number of unfilled positions.
Allocation supplies the initial index. Each store transfers one owned
result and reduces the index by one. The publication rule needs index
zero. The theorem `prepare_group` gives the group the same contract as a
single job. It can therefore be used inside another group.

The theorem `success` describes the whole path through allocation, each
conversion, storage and delivery in both directions. The corresponding
`failure` theorem distinguishes allocation failure from one failed
conversion after a successful prefix. In the latter case the worker
processes all remaining units **before** abandoning the partial container.

[Storage laws](../theories/Runtime/BuildPayload.v) relate a private prefix
to the published contents. The `known` theorem specializes them to jobs
with known successful results. The `unwind` theorem exposes the reverse
release order for private containers destroyed immediately.

[One implementation](../theories/Runtime/BuildSequence.v) keeps the
prefix private until a batch install. It assumes no escape of partially
initialized storage. Completed lists use the existing construction
model. The tuple path also includes the empty singleton and publication
step. Theorems `tuple_equiv` and `automatic_equiv` recover the original
[object contract](build-value.md) for any number of `N` units, on success
and on failure.

## Processing unused arguments

CPython's [cleanup loop](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L106-L130)
still runs converters. Simply releasing the remaining transferred
references would miss their effects.

1. Attempt to obtain scratch space, even for an empty suffix. A failure
   here can replace the original error.
2. Take the pending exception and run the next job with a clear
   indicator. Restore the saved exception. If the job raised, installing
   the saved error [releases the secondary error](https://github.com/python/cpython/blob/v3.13.15/Python/errors.c#L25-L30).
   This step can run code.
3. Keep successful results in scratch space when available. Otherwise
   release each one immediately. Continue with the next job.
4. Release any held successes in reverse order. Failed jobs left holes.

The [runtime relation](../theories/Runtime/BuildDrain.v) permits each
release to change the world. Its [Iris implementation](../theories/Iris/BuildDrain.v)
keeps the saved exception rooted during each job. The theorem
`run_discard` returns the resources promised by every job alongside the
resulting pending exception. The storage and exception primitives remain
obligations for a runtime implementation. The scratch model describes
the choice of release order and assumes immediate destruction of the
private scratch tuple.

## Dictionaries

[Dictionary construction](../theories/Runtime/BuildMap.v) pairs the
direct children of a dictionary. A converter uses two C arguments but
supplies one child. An odd child count raises a diagnostic and still
runs cleanup on every child. After a successful allocation, each pair
is converted key first, value second. Assignment can invoke hashing or
equality and may change the world on either exit. On success, the
worker drops its temporary references to the key and then the value
before moving to the next pair.

If assignment fails the worker processes all later pairs first, then
drops the key, the value and the dictionary in that order. A key
conversion failure includes the paired value in the unused suffix.
The [Iris worker](../theories/Iris/BuildMap.v) keeps a separate root for
every live temporary through assignment, including when key and value
alias. It returns the original dictionary identity on success. Its
contents depend on the actual assignment and release effects.

The [sequence](../theories/Iris/RealizeBuild.v) and
[dictionary](../theories/Iris/RealizeMap.v) proofs also compose total
logical implementations of the primitive services and jobs. A
language binding with a partial-correctness WP can use the ordinary
rules without a termination claim.
