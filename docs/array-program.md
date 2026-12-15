# Executable sequence construction

`Runtime/ArrayProgram.v` implements the [array worker](array-drain.md)
with deterministic operations. A finite simulation can finish with a
result, finish with an exception or exhaust its simulation budget. The
last case gives no runtime result. The theorem `trace_exact` proves both
directions between a finite relational execution and some successful
simulation, including exceptional executions.

## Capacity

`Runtime/ArrayCapacity.v` expresses requests in mathematical slot counts.
The formulas specialize the fresh-list append and tuple builder paths
in CPython 3.13.15, in `Objects/listobject.c` and `Objects/abstract.c`.
They apply to a private destination with a single incoming item at each
step. A storage service determines which counts its target can represent
and allocate.

| Request | List | Tuple |
| --- | --- | --- |
| Initial estimate | Round up to an even number of slots. | Request exactly the estimate. |
| Append at capacity | For new length `n`, round `n + floor(n/8) + 6` down to a multiple of four. | Add ten slots, then add a quarter of that new count rounded down. |
| Final adjustment | Reconsider allocation below half the old capacity rounded down. | Trim unused slots. |

The proofs establish sufficient capacity at every successful store and
exact tuple size on delivery. They cover estimates smaller and larger
than the actual yield count. The formulas do not certify C arithmetic,
byte sizes, allocator layout or the allocator implementation.

## Transfer on resize

`Runtime/ArrayResize.v` separates three outcomes. `Moved` returns storage,
possibly with a different identity. `Rejected` leaves the old cursor
with the caller, which must cancel it. `Consumed` transfers the old cursor
to the service. On growth failure the incoming item is still separate
from the old prefix and the operation releases that occurrence. The
service controls the world after consuming old storage, so previously
installed references can be represented explicitly if they survive.

`Runtime/ArrayShape.v` proves the initialized prefix stays within the
available storage. It derives the collection storage laws from delivery
and final iterator-release conditions.

## Roots and examples

`Iris/RootExchange.v` handles lists of owned occurrences in a fixed pool
of live identities. Each root in a private cursor, completed payload or
retained prefix is accounted for separately. The exception indicator
owns its own reference. The pool keeps identities available throughout
the computation. This interpretation proves ownership transfers and
logical updates independently of physical object allocation or finalizer
execution.

`Iris/ArrayProgram.v` realizes the bounded worker via those exchanges.
The two `ArrayDrainExample.v` modules prove progress from the number of
remaining input items, independently of the hint. One example starts with
a zero estimate, yields the same item twice, then yields the iterator
itself. The returned tuple has a new identity after growth. Its contents
include two item roots and an iterator root in addition to the original
iterator reference. Error examples distinguish a refused growth,
a consuming growth with a retained prefix, a failed trim and a failed read.

`Runtime/ArrayClient.v` composes these operations with a known source and
ordinary length slot. The postconditions in `examples/collections/Capacity.v`
specialize both existing C clients to this profile, including the exact
final contents on success and the pending exception on failure. The
error profiles are choices of the mathematical storage service.
