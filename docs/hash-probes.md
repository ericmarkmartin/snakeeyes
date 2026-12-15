# Reentrant dictionary and set lookup

The ordinary contracts in `Dictionary.v` and `Mutation.v` allow a
runtime to supply its own storage operations. `Runtime/HashProbe.v`
gives one refinement for a runtime with open-addressed tables.
`Runtime/TableLookup.v` projects the stored key and value separately.
This matters when comparing two distinct keys that happen to be equal.

## Probe order and lifetime

`Runtime/ProbeOrder.v` separates the indexing policy from the rest of
the search. The CPython profile models the perturbation recurrence in
3.13.15 `Objects/dictobject.c` and the additional linear probes in
`Objects/setobject.c`. Its capacities are powers of two dividing the
unsigned machine modulus. The initial bit pattern accounts for negative
hashes. This profile assumes a stable table between callbacks and covers
the ordinary GIL build.

`compute_hash` runs once per lookup. A collision can reenter Python
through Boolean rich equality, with the resident first. The binding
pins the resident for comparison, releases it on either exit, and
checks for an error before using the decision. On success it checks
the saved allocation token and the original entry's key. It restarts
using the saved query hash if either has changed. Otherwise a hit
returns the value in the current world. A split dictionary can have a
resident without a value for this instance.

The binding supplies a faithful table view, the cached hashes and any
exact Unicode shortcuts. Its token must support the allocation check.
`Runtime/ProbeStorage.v` proves that the CPython policy stays in bounds
for reachable probes when the capacity stays positive and a matching
token preserves capacity. It relates combined dictionaries to the
cells from `DictStorage.v`. The table's in-memory layout and the
concurrent free-threaded lookup algorithm remain outside these proofs.

## Iris and the API boundary

`Iris/HashProbe.v` uses the guarded loop rule to handle arbitrary
numbers of collisions and restarts. The comparison branch receives a
temporary root. The revalidation branch receives only identities and
evidence of a reachable comparison. `Iris/ProbeStorage.v` derives
candidate and answer roots from a combined dictionary and proves
that removing both edges of a pair preserves a separately held root.

`Iris/TableLookup.v` exports membership and set discard. Discard
passes the actual resident to the removal primitive. A successful
dictionary read has two publication paths in `Iris/DictionaryProbe.v`.
The borrowed path exposes the current address. The owned path retains
the result before publishing its handle and status.

## Suppressed exceptions in CPython 3.13.15

In `Objects/dictobject.c`, `dict_getitem` calls
`PyErr_FormatUnraisable` on a hash failure. A KeyError raised during
the subsequent key comparison is instead silently cleared. Both cases
return a null borrowed result. The model assumes no pending exception
on entry. `CAPI/DictionaryProbe.v` gives a stronger contract for this
behavior and proves that it implies the existing suppressing contract.
The checked and owned APIs propagate both errors.

## Examples

`Runtime/ProbeOverride.v` connects direct Python `__hash__` and
`__eq__` descriptors to colliding query and resident objects. The
generated C clients in `examples/dictionary/Lookup.v` and
`examples/mutation/Tables.v` specialize to six traces.

| Callback effect | Observable outcome |
| --- | --- |
| Replace the value | The dictionary returns the new value after one equality call |
| Remove the resident | A retry crosses the tombstone and reports absence |
| Resize once | A second comparison occurs with no second lookup hash |
| Raise during hashing | The probe is skipped |
| Raise during equality | The resident is released with the error pending |
| Reinsert the query from the resident's finalizer | The retry finds the query itself and discard removes it |

The native checks exercise all six cases and count query hash and
comparison calls. They resize only on the first comparison. A separate
Rocq example, `no_retry_bound`, shows that replacing the backing
allocation every time admits no finite return in the probe relation.
The guarded loop theorem is a partial correctness result.
