# Object construction and calls

A caller that holds a class can prove which initializer will run only
with evidence about the result of the creator. A creator may return
a different object or replace a method on a subclass.

## Selecting the call

[Runtime/CallDispatch.v](../theories/Runtime/CallDispatch.v) keeps the
runtime's vectorcall, call-slot and noncallable distinction. A second
selector identifies the behavior of the selected entry. It may use
the existing implementation, built-in type application or a Python
`__call__` slot. For example, a metaclass can override `__call__`.
A noncallable always retains the original failure semantics.
`installed_exact` relates that selection to the original `apply_call`.

[Runtime/TypeCall.v](../theories/Runtime/TypeCall.v) follows the
[built-in type call](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L1954-L2018).

1. A single positional argument and no keywords to the built-in
   `type` object return the argument's actual class. Other calls to
   that object require three positional arguments before the creator
   can run. Metaclasses that inherit the slot skip the special test.
2. Select a creator and invoke it. Missing slots and creator exceptions
   bypass initialization.
3. In the world left by creation, read the actual class of the result.
   Identity or a runtime subtype relationship admits initialization.
   The check bypasses `__class__` and `__instancecheck__`. An unrelated
   result transfers directly to the caller.
4. Select the initializer of the returned object's class. A missing
   initializer or successful initialization transfers the creator's
   reference. On failure release it while preserving the exception.

[Runtime/MethodConstructor.v](../theories/Runtime/MethodConstructor.v)
supplies the [Python-defined creator and initializer](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9831-L9878)
and [call slot](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9585-L9609).
The creator uses ordinary attribute access on the class and prepends
the class explicitly. The initializer and call slots use implicit
special lookup and prepare a target through the descriptor protocol.
The target is released before validating the initializer's result. A
non-`None` result sets an error before releasing the invalid result and
then the instance. Cleanup can run additional code at every release.

## Resource obligations

[CallFrame](../theories/Iris/CallFrame.v) preserves the invocation
arguments across target preparation and release. Positional frames
specialize to the existing invocation rule. Packed frames protect the
tuple and optional dictionary independently of the target. A proof
about their contents at entry need not survive either callback.
The Python methods may receive unpacked values or a new keyword
dictionary. Only the runtime frame is reused.

[MethodConstructor](../theories/Iris/MethodConstructor.v) derives an
ordinary `__new__` read from a loan of the class and interned name.
[TypeCall](../theories/Iris/TypeCall.v) composes creators, actual-class
selection, initializers and releases. [CallDispatch](../theories/Iris/CallDispatch.v)
lets each implementation require the selection evidence for its own
branch. [PackedCall](../theories/Iris/PackedCall.v) derives the existing
no-argument, tuple and keyword contracts using handle loans and a
publisher for the returned reference. A concrete implementation must
still prove the component operations and their binding to its WP.

## Executable cases

[ConstructorCases](../theories/Runtime/ConstructorCases.v) uses one
finite graph per run. The creator replaces the subclass initializer
and returns a new subclass instance. The exact trace distinguishes
five outcomes including an unrelated return, faults in either
callback and an invalid initializer answer. A subsequent inherited
`__call__` returns the receiver itself.

The [Iris proof](../theories/Iris/ConstructorCases.v) allocates that
graph with independent caller roots. On success it proves ownership
of both the instance and an alias returned by the inherited call.
In the error case the invalid result retains the instance. Retiring
the instance first would violate graph closure. The proof protects
the error root, then retires both temporaries in order using
[scoped allocation](../theories/Iris/ScopedAllocation.v).
Those retirement rules require freshness, closure and no other roots.
An implementation with additional edges or resurrection needs a
different cleanup proof.

[Constructors.v](../examples/calls/Constructors.v) specializes the
generated Limited API clients for `PyObject_Call`,
`PyObject_CallObject` and `PyObject_CallNoArgs`. The proofs assume
the API contracts for the described callback behavior.
[Native checks](../examples/calls/check_calls.py) exercise the same
paths, including the order of two finalizers. They do not establish
a refinement theorem for the CPython implementations.
