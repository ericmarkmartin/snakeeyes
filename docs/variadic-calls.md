# Passing objects to callbacks

The [runtime operations](../theories/Runtime/VariadicCalls.v) route all four
calls through [vector dispatch](vector-arguments.md). A callable can be
implemented in Python or by an extension. Its contract describes the
world and exception when it returns. The argument builder and lookup
steps differ between entry points.

## A tuple argument

Suppose `t` holds `(a, b)` and `f` accepts any positional arguments.

| Call | Positional arguments seen by the callback |
| --- | --- |
| `PyObject_CallFunctionObjArgs(f, t, (PyObject *)NULL)` | `t` |
| `PyObject_CallFunction(f, "O", t)` | `a, b` |
| `PyObject_CallFunction(f, "(O)", t)` | `t` |
| `PyObject_CallFunction(f, "OO", t, t)` | `t, t` |

[CPython expands](https://github.com/python/cpython/blob/v3.13.15/Objects/call.c#L517-L565)
a sole tuple in the formatted argument stack, including tuple subclasses.
It reads the stored items directly. With parentheses, the outer tuple is
the one that gets expanded. The `grouped` theorem accounts for allocation
failure and release of this temporary on either callback exit.

The [ObjArgs wrappers](../examples/variadic_calls/variadic_calls.c)
supply a typed null sentinel themselves. The [proofs](../examples/variadic_calls/Proof.v)
check the sentinel cast and the argument loads. Inputs are non-null.
They can alias, including when the callable receives itself as an
argument. `PyObject_CallMethodObjArgs` uses the same lookup and leading
argument rule as `PyObject_VectorcallMethod`. A bound result omits the
receiver on the onward call.

## When does ownership change?

`PyObject_CallMethod` [looks up the attribute and checks callability](https://github.com/python/cpython/blob/v3.13.15/Objects/call.c#L615-L650)
before processing the [object format](build-value.md).
The [Iris contract](../theories/Iris/VariadicCalls.v) records whether
this step was reached. If lookup fails or the attribute is noncallable,
the client still owns its `N` inputs. Once conversion starts with this
profile, all `N` inputs are consumed, including on a later failure.
A null return alone cannot distinguish these cases. For a non-null
function target, `PyObject_CallFunction` processes the inputs before
trying to invoke even a noncallable object.

`run_missing_transfer` recovers a transferred argument from evidence
that lookup must fail. `run_named_transfer` uses evidence of a known
callable to prove consumption and account for cleanup of the attribute.
The [CPython observer](../examples/variadic_calls/probe.c) checks the
reference count after a miss, a noncallable attribute, successful and
raising methods and a noncallable function target.

## Scope

The contracts here stay within CPython's five-entry local stack.
A method called through ObjArgs reserves one position for the receiver.
The formatted cases use valid object-only formats, a non-null format
string, and live inputs. Argument cleanup follows stack order and can
run finalizers. The [native tests](../examples/variadic_calls/check_variadic_calls.py)
exercise descriptor lookup, Python exceptions, tuple subclasses and
aliasing. The [variadic projection](variadic.md) is still a binding
assumption.
