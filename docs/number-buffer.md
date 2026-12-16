# An exporter that changes during PyNumber_Long

The [sized conversion rules](long-input.md) permit callbacks during decimal
conversion and during cleanup. This example instantiates the exporter path
with a small object graph, an outstanding export table and an executable
choice of callbacks. The source has no numeric conversion slot or
`__trunc__` method. `Runtime.BufferRoute.selects_buffer` proves that the
full numeric dispatch reaches its buffer operation in every state of the
example.

## An input with two visible spellings

A source returns a writable memory view. Its first 6001 bytes are ASCII
ones, followed by a zero byte and a hidden suffix. A separate proxy owns
the export and retains the source. The wrapper copies the input into an
immutable byte string. The raw parser sees just the ones.

`Runtime.BufferSpelling` proves the prefix grammar and digit count by
induction. More than 6000 digits select the replaceable Python decimal
helper with the limit disabled. The proof never needs the value of that
6001-digit number. The helper changes the first eight bytes of the source
to `23456789` and returns a large integer subclass instance. The model
allows this return precisely because this helper is untrusted.

The sized wrapper rejects the provisional answer when it checks the end
position. In this scenario releasing the integer replaces the source
class's release method. The error reports the original copy beginning
with `11111111`. During cleanup, the proxy looks up the new release method,
which reads the changed digits and sees an outstanding error in the model.
The error remains pending. CPython saves it while invoking the Python
method and restores it afterward.

`Runtime.BufferCases.partial_trace` proves the event order and the method
identities before and after the release. `Iris.BufferCases.after_partial`
runs the logical binding from a freshly allocated graph and recovers the
receiver root, the edited graph, the pending value error and an empty
export table. `examples/conversion/BufferCases.v` proves the corresponding
NULL return for the generated client. The C proof assumes the ABI contract
for the selected runtime. The logical binding establishes its counterpart
for logical handles. An end-to-end proof for CPython would additionally
need to connect these handles and services to its concrete C implementation.

## Resource accounting

`Runtime.BufferService` describes a successful acquisition as insertion of
one fresh registration. Other registrations survive both acquisition and
release. `Iris.GraphExport` couples the graph to a ghost map. Registering a
view issues a ticket containing a root for its provider. Closing consumes the
ticket and discharges that root, preserving the pending error. The logical
descriptor uses a unit cell. Its fields are checked against the registered
view. No physical byte permissions are inferred from the ticket.

`Iris.Transfer` factors a common form of binding with a logical index. Its
realizability is equivalent to an Iris update from the precondition to the
postcondition at each index. `Iris.EditUpdate` supplies the update for an
object graph, which the export rules compose with a table update. The regular
parser, copy and diagnostic operations can frame the unchanged registration.
Closing checks the registration against the then-current world.

The generic table supports distinct simultaneous tickets. This instance
has one slot and rejects another open request while occupied. Object names
for both possible copies and the provisional integer are reserved. The heap
proof accounts for roots and class edits. It leaves object retirement and
the internal implementation of finalizers to the runtime. Capacity is
deliberately finite. Unreserved copies and arithmetic outside the supported
paths can fail allocation. The public numeric proof admits the exporter
as receiver only.

## Checked outcomes

| Case | Result | Cleanup |
| --- | --- | --- |
| `Good` | Exact integer 37 | Release error reported as unraisable |
| `Refused` | Type error replacing the acquire error | No export to release |
| `OutOfMemory` | Allocation error | Release the view without parsing |
| `Malformed` | Value error replacing the raw syntax diagnostic | Release error reported as unraisable |
| `Partial` | Value error describing the immutable copy | Drop the provisional result, then bytes, then call the replacement method |
| `HelperFailed` | Original helper exception | Drop the bytes and run the original method on changed data |

`Runtime.BufferCases.conversion_at` and `Runtime.BufferRoute.number_at`
prove the exact outcome in each case. `Iris.BufferCases.all_outcomes`
establishes executions from an empty table. The generated client theorem
`wp_recover_table` separates out that empty authority again on every exit.
The native `check_buffer_conversion` and `check_buffer_snapshot` cases in
`examples/conversion/check_conversion.py` test the callback order against
CPython 3.13.15. Allocation failure is modeled without inducing memory
exhaustion. The relevant implementation paths are `PyNumber_Long` and
`PyBuffer_Release` in `Objects/abstract.c`, `_PyLong_FromBytes` in
`Objects/longobject.c`, and `bufferwrapper_releasebuf` and
`releasebuffer_call_python` in `Objects/typeobject.c`.
