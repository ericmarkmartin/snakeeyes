# Resizing a list during a condition

The generated methods in [length.c](../examples/length/length.c) call
`PyList_Append(self, self)`. The [spare capacity](spare-dispatch.md)
proof only needs a free slot. This version permits a full pointer array,
including an empty list with no storage. Both an in-place append and a
successful resize append one self-edge. If allocation fails, the list
retains its original count, edges, contents and client roots.

## One contract for both implementations

[Runtime.FallibleAppend](../theories/Runtime/FallibleAppend.v) leaves
the allocation decision open. Its `reply` relation either records the
updated graph and the method's success value, or records a permitted
exception with the original graph. The choice of permitted exceptions
can depend on the input world. `budget_refines` embeds the deterministic
size-budget profile on represented lists when its memory error is
permitted.

[Iris.FallibleAppend](../theories/Iris/FallibleAppend.v) lifts that
refinement to the borrowed list interface. It derives the method result
by running the append binding and returning a constant only on success.
The same loan is returned on either exit. The proofs apply to a logical
backend or to the C specialization.

## CPython reserve and ownership

[ListAppendApi](../implementations/cpython/ListAppendApi.v) exposes the
input exception reserve through `at_pool`. Its `wp_append_pool` proof
uses the installed memory callback, the resize and reference rollback
paths and the interpreter's memory-error reporter. Success keeps the
same pool. Failure consumes the head of the free-error list and tracks
the selected instance, or uses the last-resort instance if the list
was empty. Hiding the pool recovers the original `wp_PyList_Append`
contract.

[ListAliasAppend](../implementations/cpython/ListAliasAppend.v) uses
the existing live row to extend the runtime's protection obligation
for the duration of the call. The two borrowed argument positions can
then share a pointer without a second root or a second physical retain.
[ResizeSlots](../examples/length/ResizeSlots.v) connects this theorem
and the generated Boolean and length methods to the shared contract.
A supplied function maps the selected physical exception to a logical
identifier. The pending indicator still owns the selected address and
the post-call reserve. The logical queue fields are parameters that
stay unchanged during append. The CPython resources model the graph,
counts, list storage and exception state.

## Observable control flow

[ResizeTrace](../examples/length/ResizeTrace.v) proves exact Palladium
trace characterizations. [ResizeGraph](../examples/length/ResizeGraph.v)
and [ResizeChoice](../examples/length/ResizeChoice.v) connect the
generated clients and actual CPython dispatchers to those traces.

| Client path | Success | Allocation failure | Palladium steps on success / failure |
| --- | --- | --- | --- |
| Guard with Boolean method | 0 | −1 with pending error | 2 / 1 |
| Guard with inherited positive mapping length | 7 | −1 with pending error | 2 / 2 |
| AND with Boolean method | New reference to first operand | NULL with pending error | 3 / 1 |
| OR with Boolean method | New reference to second operand | NULL with pending error | 3 / 1 |

The Boolean method returns the append status, so its successful result
is false. An exception stops before any `Py_NewRef`. A successful
choice uses the updated physical counts. The alias corollary starts
with one root and retains an independent result even when the list
contains itself.

The proofs require the installed code and class tables, a represented
published row with the selected subclass, and the allocator and
exception resources of the CPython list implementation. They do not
predict whether a particular allocation will succeed. The
[native regression](../examples/length/check_length.py) observes real
growth from four to eight slots on each path, checks identities and
counts for aliased and distinct operands, and releases the new
references. A separate capacity-limited Python method exercises
exception propagation. The native tests leave the interpreter's
allocator unchanged.
