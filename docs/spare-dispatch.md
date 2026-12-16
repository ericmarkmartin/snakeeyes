# Following a condition through CPython with spare list capacity

[SpareDispatch](../examples/length/SpareDispatch.v) discharges the
[self-append premise](graph-slots.md) for an invocation with space
in the current list allocation. It links the generated clients and
extension methods to the CPython truth and size dispatchers, the
inherited list length body and the implementation of `PyList_Append`.
The guard runs the actual slot selected by the supplied class tables.

## What the runtime owns

The list representation ties the physical pointer array and writable
size to the published graph row. Its reference counts account for
roots and internal edges. [ListSizeLoan](../implementations/cpython/ListSizeLoan.v)
opens the receiver's type pointer and size for the dispatcher.
Returning both closes the runtime before the callback can mutate the
list. [ListSelfAppend](../implementations/cpython/ListSelfAppend.v)
updates the pointer array, count and graph together. A single root
protects both occurrences of the same pointer.

[SpareGraph](../examples/length/SpareGraph.v) proves a matching
Palladium run and a CPython append transition on the same updated row.
With an empty inherited mapping the guard returns zero without
requiring any spare slot or size service. On a nonempty list, an
inherited mapping leads to the sequence callback, which appends and
returns seven. A Boolean append callback also adds a list edge but
reports false, so the size call is skipped.

[SpareChoice](../examples/length/SpareChoice.v) follows the selected
operand into `Py_NewRef` using the updated physical counts. It
establishes an additional result root even when the implementation
uses a saturating increment. Its alias case starts with one caller
root and returns two roots for that same object, in addition to the
list's self-edge.

## Filling a four-slot array

[SpareExample](../examples/length/SpareExample.v) composes three
generated calls on one initially single-item `TruthBox`. The caller
keeps both selected references until all three calls have finished.

| Call | C result | Stored entries | Self-edges | Roots held by the client |
| --- | --- | ---: | ---: | ---: |
| Initial row | | 1 | 0 | 1 |
| OR with itself | Receiver pointer | 2 | 1 | 2 |
| AND with itself | Receiver pointer | 3 | 2 | 3 |
| Guarded length | 0 | 4 | 3 | 3 |

A second proof starts with the same three-entry row in the
`AppendBox` installation. The inherited mapping count is positive.
The generated guard now returns seven while filling the last slot.

The concrete proofs assume a four-pointer allocation ticket, a
represented live row, installed table fields and the relevant code
entries. The general versions only require the spare capacity needed
for this call. They cover successful in-place growth. [Resizing and
allocation failure](resize-dispatch.md) use the full allocator and
exception reserve services.
The [native test](../examples/length/check_length.py) checks capacity
from the list's storage size, observes five additional references
after the three calls, then clears the list and releases both results.
