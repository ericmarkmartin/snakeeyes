# Converting a Python method result to a length

A successful `__len__` method returns an owned object. Both the
[size contract](methods.md) and the [truth fallback](method-truth.md)
use the same conversion from that object to a bounded, nonnegative
length.

## Index conversion

[Runtime/MethodIndex.v](../theories/Runtime/MethodIndex.v) describes
the [internal index protocol in CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Objects/abstract.c#L1410-L1451).
It shares the integer observations used by
[Runtime/Integral.v](../theories/Runtime/Integral.v).

* An integer input, including an integer subclass, acquires a fresh
  reference to the same object. It skips any `__index__` override.
* Other inputs use class-based `__index__` lookup and descriptor
  binding. A returned exact integer passes directly to the caller.
* A returned strict integer subclass triggers a warning in this
  profile. The warning can run code and raise an exception. Success
  preserves the integer's mathematical value and transfers its root.
  Failure releases the temporary with the error pending.
* A missing method or a returned non-integer takes the corresponding
  error path. A held non-integer is released after setting the error.

A successful result carries an object identity and a mathematical
integer. `method_integers` also supplies a signed primitive extraction
model by releasing that temporary and keeping its numerical value.
The public `PyNumber_Index` has a further exact-integer normalization
step outside this internal protocol.

## Narrowing and cleanup

[Runtime/LengthConversion.v](../theories/Runtime/LengthConversion.v)
preserves the order in [the length slot](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9266-L9291).
The original method result stays owned across index conversion and
is released on either outcome. A successful conversion leaves the
integer independently owned, even when both references are aliases.

| Index result | Remaining operations |
| --- | --- |
| Exception | Propagate the exception after releasing the original result. |
| Negative integer | Release the integer, then signal a negative-length error. |
| Above the signed maximum | Signal overflow, then release the integer while preserving the exception. |
| Within bounds | Release the integer and return its length. |

The sign check precedes narrowing. A negative integer below the signed
minimum still follows the negative-length branch. The general protocol
accepts effectful releases and error constructors. A binding must
justify the error classes and the target bound.

[LengthEvents](../theories/Runtime/LengthEvents.v) proves an executable
trace observer gives exactly the permitted release and exception order
for its instrumented operations. Examples include a failing index call,
an extreme negative result, overflow and two releases of the same
identity.

## Iris contracts

[MethodIndex](../theories/Iris/MethodIndex.v) composes method lookup,
binding, call and cleanup with integer observation, retention, return
validation and the warning path. [LengthConversion](../theories/Iris/LengthConversion.v)
uses the index contract to discharge the shared
`length_conversion_spec`. These rules leave each implementation and its
resource interpretation to the binding. A mixed-language program would
also require an interoperability proof.

[IntegerLength](../theories/Iris/IntegerLength.v) gives a client rule
for a known function returning an integer in range. Its hypotheses
describe the body, integer value and cleanup effects. A separate
resource proof duplicates the integer root and releases both references,
restoring the original root multiset even in the presence of other
aliases.
