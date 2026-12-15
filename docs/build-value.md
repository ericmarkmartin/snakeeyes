# Building values from object arguments

The [C clients](../examples/build_value/build_value.c) cover a flat sequence
of `O` and `N` units, optionally enclosed in one pair of parentheses.
For instance, the following formats give different results.

| Format | Success result | Client obligation |
| --- | --- | --- |
| Empty | Python `None` | No arguments |
| `()` | Empty tuple | No arguments |
| `O` | New reference to the input | Lend a live reference |
| `N` | The transferred reference | Give up one strong reference |
| `(O)` | A singleton containing the input | Lend a live reference |
| `ON` or `(ON)` | Pair | Lend the first input and transfer the second |

The [runtime relation](../theories/Runtime/BuildValue.v) describes
grouping and ownership without using C pointers or cursors. The
[Iris contract](../theories/Iris/BuildValue.v) permits one loan to
justify repeated `O` positions. Repeated `N` positions each require a
root. The `build_group` proof uses [tuple publication](tuple-pack.md)
and discharges the transferred roots after installing the tuple edges.

A single ungrouped C null argument has a separate rule. It propagates a
pending exception unchanged or reports a system error if none was set.
This differs from passing a live reference to Python `None`.

## Allocation failure

CPython still processes the remaining arguments to collect the transferred
references if tuple creation fails. Its
[`do_ignore` helper](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L106-L130)
tries to allocate a temporary tuple. In the ordinary immediate destruction
case, that tuple releases its elements in reverse order. If the temporary
allocation also fails the helper drops each argument immediately in forward
order. The second failure can change the pending exception. The contract
represents the temporary allocation by a relation on worlds and errors.
Each release can have effects. A separate release does not run for an
`O` position whose temporary increment is balanced while its input is live.

The `disposal_order` theorem gives both orders for `NN`. A
[CPython-only probe](../examples/build_value/probe.c) forces one or both
allocations to fail and observes the destruction order with two capsules.
The probe runs in a separate process with full headers. The
[ordinary native checks](../examples/build_value/check_build_value.py)
exercise aliasing, reference counts, empty formats and exceptions.

## Entry points

[`Py_BuildValue`](../examples/build_value/Proof.v) uses the
[checked variadic projection](variadic.md) at arities zero, one and two.
`Py_VaBuildValue` forwards an existing cursor. On this pinned implementation
[`va_build_value`](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L507-L531)
works on a copy. The V contract returns the cursor active. Reading the
same pointer bits again requires separate evidence for any associated
ownership. The native observer calls the V wrapper twice on the same
cursor with retained inputs.

Other units, converters, deeper nesting and null elements within a group
are outside this profile.
