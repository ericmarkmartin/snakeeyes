# Reflected comparison through Python methods

For `x < y`, a strict subclass on the right can get the first attempt
through `y.__gt__(x)`. A callback can change the left class before the
next lookup. The proof in [ReflectedComparison.v](../theories/Runtime/ReflectedComparison.v)
uses a class graph where that callback replaces `__lt__` on the base
class and an instance attribute shadows `__gt__`. Only the class entry
participates in special method selection.

| Right-hand attempt | Next action | Object result | Boolean result |
| --- | --- | --- | --- |
| Returns `NotImplemented` | Drop the marker and look up the replacement | Object 8 | False |
| Method body raises | Drop the callable with the error pending | Body error | Body error |
| Descriptor getter raises | Clear the error, decline and look up the replacement | Object 8 | False |

The last row follows the pinned CPython 3.13.15
[Python class comparison slot](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9730-L9746).
It is specific to that lookup path. The
[outer dispatcher](https://github.com/python/cpython/blob/v3.13.15/Objects/object.c#L994-L1093)
propagates exceptions returned by a slot. It also decides which operand
gets priority and when to fall back to identity or a type error.

## Protocol and proof boundaries

[Runtime.MethodComparison](../theories/Runtime/MethodComparison.v)
instantiates the [comparison dispatcher](comparison.md) with the
[method model](methods.md). The runtime supplies slot presence, MROs,
descriptor behavior, depth checks, marker identity, truth testing and
cleanup effects. A native slot can still implement the dispatcher
contract directly.

[Iris.MethodComparison](../theories/Iris/MethodComparison.v)
proves the reflected call interchanges operands and swaps the operation.
Its two argument resources return in their original order.
[Iris.ComparisonResult](../theories/Iris/ComparisonResult.v) consumes a
declined result and transfers an accepted one. The Boolean path performs
truth testing and drops that accepted result even if testing raises.

[Iris.MethodGraph](../theories/Iris/MethodGraph.v) gives graph updates
that retain a captured method and acquire an independent result root
before releasing the target. The [graph example](../theories/Iris/ReflectedComparison.v)
proves closure and carries out the class update under those resources.
The Boolean path ends with exactly the two original operand roots.
The event traces are logical effects. The graph tracks strong references
independently of the runtime's storage layout.

[The C client proofs](../examples/calls/Reflected.v) specialize the
existing generated forwarders to this model. They assume the corresponding
API contracts. The [native tests](../examples/calls/check_calls.py) check
all six cases against CPython, including callback order, result identity
and exception identity. A proof that CPython implements those contracts
would require a separate refinement argument.
