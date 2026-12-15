# Truth tests through Python methods

[Runtime/MethodTruth.v](../theories/Runtime/MethodTruth.v) connects
[method binding](methods.md) to the shared truth protocol. For a
Python-defined class the model looks up special names along the
receiver's class order, skipping attributes stored on the instance.

| Class lookup | Action |
| --- | --- |
| Found `__bool__` | Bind and call it. Check that the result really is a Boolean. |
| Missing `__bool__`, found `__len__` | Bind and call the length method. Test its validated length for nonzero. |
| Both missing | Return true without invoking a method. |

An exception during lookup through a descriptor, a raised call or an
invalid Boolean result ends the selected route. There is no retry with
`__len__`. In particular, returning the plain integer 1 from `__bool__`
raises a type error. An implementation supplies the exact Boolean test
and the error operation. The general [truth relation](../theories/Runtime/Truth.v)
also supports native singleton paths and extension types with a distinct
choice of length slot.

## Temporary values and callbacks

The [Boolean slot in CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9426-L9474)
keeps the callable until it has checked and released the result.
If checking fails, both releases run with the pending exception.
The [length slot](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L9266-L9291)
releases its callable before converting the returned object to an index.
These orders matter because either release may run code.

[The Iris implementation proof](../theories/Iris/MethodTruth.v)
assembles `generic_truth_spec` from dispatch, target preparation, call,
validation and release contracts. Both method routes use the same
target and owned result protocols. Each operation receives the world
left by the preceding operation.

## A method that replaces itself

[MethodTruthDispatch](../theories/Iris/MethodTruthDispatch.v) models
two calls on one receiver. Its instance has a shadowing `__bool__`
attribute and its class defines both special methods. The first class
method replaces the class entry with a different function and returns
false. The second query finds the replacement and returns true.

The proof keeps the old function rooted through the class update.
It releases the result and the captured target, restoring the original
multiset of roots. `switch_call` proves both existence and uniqueness of
the method-level outcomes. `switch_client` reasons about both calls using
only the generic contract. `switching_methods` allocates the graph and
runs the client against a small two-state binding whose state bit records
whether the replacement has happened. This example proves a refinement
of that binding for its single supported receiver. It makes no claim
about executing Python source or verifying CPython's slot machinery.
