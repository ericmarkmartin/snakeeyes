# Who owns the overflow cell?

`PyLong_AsLongAndOverflow` and `PyLong_AsLongLongAndOverflow` report
range errors in an `int` cell. The C return value `-1` may denote an
ordinary success, overflow or failure. The caller must also inspect the
direction and the exception indicator. On the pinned LP64 target both
functions use the same signed range.

The two implementations in CPython 3.13.15
(`Objects/longobject.c`, lines 460–536 and 1634–1708) initialize the
cell to zero before attempting `_PyNumber_Index`. When the resulting
integer is too large or too small, they store the direction before
releasing the temporary reference. A value that fits needs no second
store. Failure during index conversion returns immediately. This order
matters if a callback can reach the same cell.

| Indexed outcome | At entry to index | At release of a valid temporary | Final cell with no external writes |
| --- | --- | --- | --- |
| Fits | 0 | Value left by index | 0 |
| Below minimum | 0 | −1 | −1 |
| Above maximum | 0 | 1 | 1 |
| Index fails | 0 | No valid temporary | 0 |

An existing integer takes the direct path with no callbacks. If the
index result is an integer subclass, index validation can issue a
warning. Promoting that warning to an exception releases the rejected
temporary inside index conversion, before the range check.

## Contracts

[Runtime/OverflowCell.v](../theories/Runtime/OverflowCell.v) records
the ordinary indexed-integer effects alongside the observed and
returned cell values. `forget_cell` recovers the ordinary extraction
effect. `safe_iff` characterizes exactly when the final value agrees
with the conventional direction at the given receiver and world.
Callbacks may read the cell or change it temporarily if the subsequent
operations restore the expected result. `isolated_exact` covers a cell
that the callbacks leave alone.

[Iris/OutputCell.v](../theories/Iris/OutputCell.v) separates ownership
of a writable destination from the representation of its initialized
contents. `cell_projection` proves equivalence with the unary contract
when the result determines the output. The
[C specialization](../theories/CAPI/OutputCell.v) connects this to the
existing `scalar_output` rule.

[Iris/OverflowCell.v](../theories/Iris/OverflowCell.v) derives the
conversion contract from a payload read, a store, index acquisition
and release. These operations pass a single cell resource in sequence.
A successful acquisition also supplies a temporary root consumed by
the release. A caller retaining a bare address has no separate
permission to use it. If the callback has an alias, its contract has to
account for the cell it receives and returns.

[CAPI/OverflowCell.v](../theories/CAPI/OverflowCell.v) proves
`isolated_spec_equiv` for the original `overflow_spec`.
`monitored_at` describes one call at a specific address, receiver and
world, useful when only that receiver knows this address.
[Output.v](../examples/integral/Output.v) verifies both generated
wrappers against that assumption and recovers the earlier postcondition
when `safe_output` holds. The C proofs assume the runtime contract.
The Iris implementation proof works independently of a C memory layout.

## Native check

The [test](../examples/integral/check_integral.py) passes a pointer to
one live `ctypes.c_int` to each C wrapper. Both the receiver's
`__index__` and its temporary answer's `__del__` have aliases. The
test observes initialization from 42 to 0, a write of 17 during index
conversion, both direction stores, a final write of 23 and the rejected
subclass warning. This exercises CPython-specific reentry behavior.
Portable callers can keep their output storage private through the
call to rely on the conventional direction rule.

## Executing the callbacks

[CellObservation](../theories/Runtime/CellObservation.v) reuses the
[integer subclass graph](long-order.md). The index callback writes 17.
The release callback stores 20 plus the value it sees. The same C return
value can therefore occur in four distinct states.

| Input via `__index__` | C return | Cell at release | Final cell | Pending error |
| --- | --- | --- | --- | --- |
| −1 | −1 | 17 | 37 | None |
| −2⁹⁰ | −1 | −1 | 19 | None |
| 2⁹⁰ | −1 | 1 | 21 | None |
| 2⁹⁰ with warning promoted | −1 | 17 | 37 | DeprecationWarning |

[CellCallback.v](../theories/Iris/CellCallback.v) tracks only the
events appended during acquisition. A method call changes the cell,
a warning leaves it intact and a release edits it again. The
[Iris implementation](../theories/Iris/CellObservation.v) threads a
single ghost variable through the graph operations and the existing
index validator. The validator and outer conversion use the same
release binding. `run_probe` constructs a closed graph and the initial
cell, and `probe_finished` realizes the whole logical execution.

[ObservedOutput.v](../examples/integral/ObservedOutput.v) proves the
corresponding conditional WPs for both C wrappers with a physical
`int` cell. It also proves the simpler contract on a large index result
if the finalizer leaves the cell unchanged. On that path the overflow
store overwrites the earlier 17. The native check runs both versions.
