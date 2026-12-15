# Arithmetic dispatch and owned results

The client contracts cover the twelve ordinary and in-place binary
operators, divmod and both power entry points.
[Iris.Operators](../theories/Iris/Operators.v) packages two or three
independent operand loans, including when arguments alias.
[CAPI.OperatorBinding](../theories/CAPI/OperatorBinding.v) proves the
existing C specifications equivalent to those contracts under the
object binding. A successful call must supply a new owned reference,
even when the result denotes an input.

## What a runtime must prove

[OperatorDispatch](../theories/Runtime/OperatorDispatch.v) factors each
relation into stages and proves the resulting operations equal to the
original `binary_call` and `power_call`.

| Stage | Selection time | Action on a decline |
| --- | --- | --- |
| In-place | At entry | Read the ordinary handlers in the new world |
| Ordinary pair | After in-place dispatch | Try the next captured handler or advance |
| Modulus for power | After both ordinary handlers decline | Reject unsupported arguments |
| Sequence fallback | After all numeric handlers decline | Concatenate, repeat or raise |

[The Iris rules](../theories/Iris/OperatorDispatch.v) require a slot's
contract only in worlds reachable after every earlier handler declined.
A decline consumes `NotImplemented`. An exception stops the search with
the pending error. Returning Python `None` is a successful result.
The `operator_publish` rule uses [Publication](../theories/Iris/Publication.v)
to transfer the successful result into a handle while preserving the
post-call world and pending exception. The logical publisher uses
object identities directly. A concrete binding supplies its own handle
and ownership relations.

[OperatorExecution](../theories/Runtime/OperatorExecution.v) provides an
executable specialization. Its equivalence theorems require proofs that
the supplied deterministic handlers and fallback compute the corresponding
relations. The shared contracts also admit nondeterministic callbacks.

## CPython 3.13.15 profile

[OperatorSlots](../theories/Runtime/OperatorSlots.v) models the
[CPython numeric dispatcher](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L927-L1119).
The pair excludes a duplicate right slot, and a strict subtype with a
distinct handler gets priority. For power, CPython clears the saved
priority right slot after a decline. A matching modulus slot can then
run after the left handler. The test fixture observes this order on
both power entry points.

The [sequence fallback](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L1139-L1193)
captures the repeat slot before converting the other operand through
`__index__`. [The Iris rule](../theories/Iris/OperatorSlots.v) uses the
world left by conversion. A negative count can succeed and yield an
empty list. In
[in-place multiplication](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L1331-L1357)
the right repeat handler is considered only when the entire left sequence
table is absent. An empty table on a heap class blocks that path.
The type and slot tables, count conversion and handler bodies remain
parameters of this profile.

The [client examples](../examples/operators/Selected.v) use the existing
generated C forwarders with [two small models](../theories/Runtime/OperatorExamples.v).

* In the power example, the left operand is a list recording each
  attempted handler. Both calls return the same object after the trace
  `[2, 1, 2]`. All three operand loans survive.
* In the repetition example, `__index__` appends an item before returning
  two, returning minus one, or raising. Ordinary multiplication sees
  the change in every case. In-place multiplication raises before
  conversion and leaves the input untouched.

[Native tests](../examples/operators/check_operators.py) exercise these
cases against CPython. [The fixture](../examples/operators/inspect.c)
creates the two test types through the Limited API. The Rocq client
proofs assume the API contracts. The native fixture and the CPython
implementation of those contracts remain outside the client proofs.
