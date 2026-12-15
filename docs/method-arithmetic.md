# Python arithmetic methods

[The outer operator dispatcher](operators.md) chooses effective slot handlers. Python classes often share one handler. The dispatcher tries it once, and [the handler](../theories/Runtime/MethodArithmetic.v) decides which ordinary and reflected methods to call. The profile follows [CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9186-L9262).

## Choosing the next call

Consider adding a base-class object to an instance of a strict subclass. If both types use the shared Python handler, the subclass can get priority by overriding `__radd__`.

1. Read the reflected method on the right **class**, using ordinary optional attribute access. A miss skips the left lookup.
2. If the right read succeeds with a value, read the method on the current left class. A miss here grants priority to the right.
3. When both reads produce values, compare them with rich inequality. The identity shortcut and the [comparison protocol](method-comparison.md) apply. Drop the left temporary and then the right one, preserving any raised exception.
4. If the comparison says they differ, look up the reflected method on the right operand **again** and invoke it. The comparison or temporary releases could have changed the method. A decline spends the temporary and proceeds to the ordinary method, with no second reflected try.
5. Otherwise try the ordinary method first. After a decline, recheck whether the operand classes have become equal. Equal classes stop reflection. If the original choice allowed reflection and the classes are still different, try the reflected method.

The [overload relation](../theories/Runtime/MethodOverload.v) proves this class-read and cleanup order as a trace. [Method invocation](../theories/Iris/MethodInvocation.v) uses the target preparation and release protocol shared with other special methods. In [vectorcall_maybe](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L2619-L2637), a missing method returns the decline marker. An exception raised by a descriptor or method body propagates.

The [slot tables](../theories/Runtime/ArithmeticSlots.v) cover ordinary arithmetic, divmod, in-place updates and power. The pinned [power slot](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9404-L9418) uses binary dispatch when the modulus is None. A real modulus bypasses reflected power and checks that the left type still uses this slot. The [in-place power wrapper](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9500-L9506) lends only the exponent to the method.

## What the proofs establish

The [Iris implementation rules](../theories/Iris/MethodArithmetic.v) compose class reads, method preparation and calls, tests, retries and releases. [The stage bridge](../theories/Iris/ArithmeticSlots.v) retains the outer dispatcher's reachability condition for native handlers. The laws are parameterized by proofs of these primitives. They make no assumptions about a native object layout.

[One exact model](../theories/Runtime/OperatorOverride.v) gives the two descriptors an inequality method which installs a replacement on the subclass and returns true. The replacement returns its receiver. The model determines the entire result and release trace. [Its graph proof](../theories/Iris/OperatorOverride.v) starts with a closed heap, holds both descriptors through comparison, captures the newly selected function and ends with an additional root for the right operand. [The generated C client proof](../examples/operators/Methods.v) uses the assumed API contract for this model to obtain that same logical object as a new reference while retaining both input loans.

[Native tests](../examples/operators/check_operators.py) exercise replacement during comparison, equal and identical method values, comparison failure, a failing descriptor, operand class mutation and the modulus rules. These tests and the conditional client proof leave verification of CPython's internal slot implementations open.
