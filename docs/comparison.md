# Rich comparison dispatch

[The existing comparison model](../theories/Runtime/Calls.v) supports
an arbitrary Python object as the result of a comparison. The Boolean
variant can run a further truth conversion and must then release that
object. Even a successful comparison can therefore become a Boolean
conversion error.

[Runtime/Comparison.v](../theories/Runtime/Comparison.v) separates
recursion entry, priority selection, attempts, fallback and conversion.
Its laws use the same ordering as the [CPython 3.13.15 dispatcher](https://github.com/python/cpython/blob/v3.13.15/Objects/object.c#L994-L1093).

* The right operand gets priority when it has the applicable slot and
  its type is a strict subtype of the left operand's type. Reversing
  the operands also swaps the requested operation. For example, the
  reverse of `x < y` tries `y > x`.
* The order is chosen once. Each attempt sees the state produced by
  the preceding attempt, including any mutations while releasing a
  declined result.
* If both attempts decline, equality and inequality fall back to
  identity. Unsupported ordering raises an exception.
* The Boolean entry can immediately answer equality and inequality
  for identical operands. Object-returning comparison still follows
  the ordinary dispatch protocol on those same operands.

## Shared operator phases

[Runtime/OperatorPhase.v](../theories/Runtime/OperatorPhase.v) and
[Iris/OperatorPhase.v](../theories/Iris/OperatorPhase.v) describe the
ordered attempt list shared with the numeric operator model. A
successful `Some obj` transfers the result, including when that object
represents Python `None`. A successful `None` means a missing slot or
a consumed `NotImplemented`. It allows the next attempt. An exception
passes through immediately.

[ComparisonDispatch](../theories/Iris/ComparisonDispatch.v) implements
the two dispatchers from their component contracts. A successful rich
comparison leaves a temporary reference for the Boolean adapter.
The truth-and-release operation consumes it on either completion.
The model treats recursion checks as a runtime operation and leaves
concrete stack accounting to the implementing binding.

## Clients and the C binding

[Iris/Comparison.v](../theories/Iris/Comparison.v) supplies common
client rules for object, Boolean and Unicode comparison. The entry
point specifies its tag representation and the ownership accompanying
a successful object result. [CAPI/Comparison.v](../theories/CAPI/Comparison.v)
proves `comparison_spec_equiv` for all three forms of the existing C
contract. The equivalence preserves the C tag, integer or pointer
encoding, returned reference, both input loans and exception state.
`wp_compare_identity` derives the Boolean identity shortcut for a C
client from the generic rule.
