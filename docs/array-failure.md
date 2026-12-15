# Predicting finite collection failures

`ArraySchedule.forecast` takes a failure policy, a length hint, a destination
kind and the actual number of yields. The model has a finite iterator and
an allocator whose decisions depend on the phase. `ArrayFailure.exact_forecast`
proves that the predicted exception agrees with the pending indicator of
the complete worker. Object values and the caller's existing references do
not enter this calculation.

| Policy | When it fails | Unread input | Retained prefix from this call |
| --- | --- | --- | --- |
| `Available` | Never | Empty | On success, all installed slots belong to the result |
| `EndError` | On the read following the last yield | Empty | Empty |
| `Refuse Grow` | On the first yield beyond initial capacity | Everything following that yield | Empty |
| `Retire Grow` | Same growth request | Everything following that yield | Initial capacity worth of items |
| `Refuse Trim` | Only if finishing requests a resize | Empty | Empty |
| `Retire Trim` | Same final request | Empty | All yielded items |

The list profile rounds an odd estimate up to an even initial capacity.
The tuple profile uses the estimate directly. With estimate one and two
yields, the list can finish without a resize. The tuple first grows and
then trims. Selecting a policy for an unreachable phase still gives the
ordinary success guarantees, including the exact element order.

`ArrayAbort` accounts for the list caller's release of its partial target
and the tuple worker's disposal or transfer of its private cursor.
`ArrayFailure.initial_failure` starts with empty storage, proves that no
partial output is visible and identifies every retained occurrence. A
growth failure logs a single release of the yielded item that could not
be stored. End-of-input failures log no such release. The separate
`interruption` record tracks the preexisting account for general worlds.

In `Iris/ArrayFailure.v`, `repeated_item` starts with three occurrences of
the same object, followed by the source object itself. With two list slots
the third occurrence is released, the source stays unread and the
retiring service holds two distinct roots for the repeated identity.
`examples/collections/Failures.v` derives null-result and pending-exception
postconditions for the existing generated sequence clients.

These results apply to the finite service model in
[Array execution](array-execution.md). Its `Other` and `Overflow` are chosen
faults. The proofs make no assumption that a particular CPython allocation
fails or that an unknown iterator's size estimate is accurate.
