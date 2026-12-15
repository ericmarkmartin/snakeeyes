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

## Arguments built from a format

The [stack model](../theories/Runtime/StackPlan.v) uses the canonical
[group grammar](build-groups.md) for `PyObject_CallFunction` and
`PyObject_CallMethod`. A top-level format unit makes one stack entry.
A group counts as one, even if it contains many children. The argument
stack itself is never packed into an implicit Python tuple. Expansion
of a sole tuple happens in the world left by the final conversion.

CPython [reserves its stack](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L533-L577)
before calling a converter. An important case is a call with six owned
references to the same object.

| Format | Stack entries | When the caller keeps the six references |
| --- | --- | --- |
| `NNNNNN` | 6 | If reserving the heap buffer fails |
| `(NNNNNN)` | 1 | Never once the function starts processing this valid format |

The [client proof](../examples/stack_call/Six.v) distinguishes an
unread input from a processed input. The [allocator probe](../examples/stack_call/probe.c)
denies one request for six pointers in the memory domain. It checks the
number of references and whether the callee ran. A tuple allocation can
still fail after processing begins. In that case cleanup consumes all
the transferred references.

[StackCall.flat](../theories/Runtime/StackCall.v) recovers the previous
flat result on the small stack. The [Iris proof](../theories/Iris/StackReserve.v)
carries the caller's original resources until the reservation succeeds.
Both the [method preflight](../theories/Iris/StackMethod.v) and the
[vector dispatch](../theories/Iris/StackApply.v) keep the callable live.
After dispatch the worker releases the objects in the original stack,
including the tuple in a single-tuple call. The vector may have received
a different list of objects.

## Converter failures and cleanup order

The [shared loop](../theories/Iris/BuildCollect.v) invokes each unit and
tracks a private prefix. The [stack worker](../theories/Runtime/BuildStack.v)
continues with the call when the stack is full. If a conversion raises,
the remaining units run during cleanup. When the scratch tuple succeeds,
it releases subsequent successes newest first. Then the
[stack releases its prefix in increasing order](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L211-L241).
A private tuple instead releases its prefix newest first.

For example, if converter 3 alone fails, the client observes the following
events. Positive numbers mark calls and negative numbers mark capsule
destruction.

| Format | Events |
| --- | --- |
| `O&O&O&O&` | `1 2 3 4 -4 -1 -2` |
| `(O&O&O&O&)` | `1 2 3 4 -4 -2 -1` |

[The shared prediction](../theories/Runtime/BuildTrace.v) takes the
release order as a parameter. [The client proof](../examples/stack_call/Callbacks.v)
uses a prediction to recover the first error, the final log and the
resources of all four converters. A separate theorem gives back all
four unspent converter permissions when method lookup must fail.
[The native test](../examples/stack_call/check_stack_call.py) checks
all 16 failure masks for five routes. It also checks mixed object,
integer and counted string arguments, including embedded nulls.

## Scope

The original object-only and ObjArgs contracts stay within the five-entry
local stack. A method called through ObjArgs reserves one position for the
receiver. The newer formatted contracts support both stack sizes. They
assume a valid, non-null canonical format and a typed fixed import.
The [C link theorems](../theories/CAPI/StackLink.v) derive the contracts
from the reader, constructors, buffer allocator, lookup, call and release
services and a proof of the concrete entry body. These are explicit
premises. The CPython observers test the behavior independently of the
[variadic projection](variadic.md).
