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

## Repeated arguments and reentrant lookup

`PyObject_CallMethodObjArgs(x, name, x, NULL)` can use one loan for
`x` and one for `name`. The [arrangement](../theories/Runtime/ObjectArguments.v)
moves the name to the target position, producing the positional vector
`[x, x]`. This also works when the target itself is an argument.
The [adapter](../theories/Iris/ObjectArguments.v) derives the ObjArgs
contract from `vector_spec` and an operation that prepares the frame
and restores the loans. `objects_exact` proves equivalence with the
original specification for the same vector model.

In the [graph implementation](../theories/Iris/ObjectVector.v),
membership in the loan list establishes liveness. The runtime temporarily
roots each occurrence independently and removes those roots from the
current multiset after dispatch. These logical roots model protection
against reclamation. They make no claim that CPython increments the
physical reference count once per borrowed argument.

The [worked example](../theories/Runtime/ArgumentAliases.v) calls the
same method twice. The getter replaces itself with a function and
returns that function as a plain value. The first invocation receives
`[x]`. On the second lookup the installed function is a descriptor,
so the invocation receives `[x, x]`. Both return `x`.
[The graph proof](../theories/Iris/ArgumentAliases.v) starts from a
fresh store and removes the original two loans after both calls.
`twice_retained` then leaves exactly two roots for `x`, and evidence
that the replaced descriptor has retired. The example also handles
lookup failure and failure inside the function. Its executable logical
service is restricted to the displayed cases, with an exclusive cell
for the event history and pending error.

The [generated C client proofs](../examples/variadic_calls/Aliases.v)
derive these same answers and final worlds from the C API contracts.
They assume the implementation satisfies those contracts.
The [native test](../examples/variadic_calls/check_variadic_calls.py)
checks the getter's retirement, both argument lists and the lifetime
of the two results by weak reference.

## When five arguments require six slots

[CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Objects/call.c#L767-L886)
performs method lookup before counting the ObjArgs stack. The fifth
explicit argument is the boundary case. A callable already obtained
from a getter receives five arguments and fits in the local array.
A method that needs the receiver gets six and requires a heap buffer.
The [boundary proof](../theories/Runtime/ArgumentBoundary.v) makes
both calls on the same receiver with exactly the same inputs. The
getter from the first call has changed the route taken by the second.

The [dynamic contract](../theories/Runtime/ArgumentStack.v) runs
reservation only for more than five arguments after this selection.
A failed reservation skips the call. The method route still releases
the selected target with the allocation exception pending. A successful
reservation gives the callback the resulting world. Cleanup releases
the buffer with the callback's pending error, then releases the target.
The [Iris derivation](../theories/Iris/StackEntry.v) composes an
allocator, lookup, vector invocation and cleanup. Argument roots
re-establish liveness after lookup and again after reservation.
`restrict_local` recovers the prior contract for the smaller domain.

[The C proofs](../examples/variadic_calls/Stack.v) cover a function
receiving itself six times and a method receiving its own receiver
five times. Each takes one caller loan for all the occurrences of that
object. The [standalone observer](../examples/variadic_calls/probe.c)
counts six-pointer requests and frees in the memory domain and checks
the arguments and the caller's reference count. It tests success,
injected allocation failure and a raising callback for each of the
function, bound and unbound routes. It restores the original allocator
after each call.

## Connecting decoded handles to the C client

The [reader](../theories/Iris/CoveredLoans.v) consumes the actual
words in order. For each word it opens one caller loan, learns the
identity and its liveness, then restores that same loan before reading
the next word. This works when the decoder needs an exclusive resource.
[The exporter](../theories/Iris/StackExport.v) holds private roots
across dispatch and returns them before the publisher consumes the
successful result root. A failure instead publishes the absent value
with the exception pending.

[The linking rule](../theories/CAPI/ArgumentLink.v) asks an implementation
to realize that sequence of operations at the selected arity.
`links` relates the logical binding to a Caesium call with its final
null sentinel. [The generated five-argument client](../examples/variadic_calls/Link.v)
then follows from the component contracts and this link. Proving the
actual CPython entry body satisfies `links` is a separate obligation.

[The checked argument proof](../theories/CAPI/CheckedArguments.v)
places the sentinel outside the list of object words. Every word in the
list must belong to the pointer table. `wp_scene_checked` and
`wp_repeated_checked` use this precondition, so the foreign body has no
obligation to decode null or unknown addresses as objects.
`restrict_arguments` derives the checked link from a previous proof
that worked with a total decoder.

### A complete logical execution

The [worked graph](../theories/Runtime/StackScene.v) gives the
receiver, its class, the method name and the selected function stable
identities. The original descriptor stays allocated during both calls.
The [trace proof](../theories/Runtime/StackTrace.v) computes both
invocations from the same six repeated occurrences of the receiver and
one name. A failure stops the pair at that point.

| Case | Last events | Successful result roots retained |
| --- | --- | --- |
| Both succeed | Free six words, then drop the selected target | 2 |
| Getter raises | Replace the class field | 0 |
| First body raises | Drop the plain function with an error pending | 0 |
| Reservation fails | Request six words, then drop the selected target | 1 |
| Second body raises | Free six words, then drop the target with the same error pending | 1 |

[Buffer ownership](../theories/Iris/AreaLedger.v) uses a multiset of
outstanding capacities. A successful reservation grants a permission
for one release. This permits nested calls of equal size without
identifying concrete addresses. [The service proofs](../theories/Iris/StackScene.v)
acquire graph roots for selected methods, returned values and raised
errors. [The execution proof](../examples/variadic_calls/Scene.v) starts
with only the two input roots, checks all five cases and excludes any
remaining buffer permission. On the second failure the first result can
still keep the receiver alive, as the native `repeated_alias` test demonstrates.

[The pointer adapter](../theories/CAPI/HandleTable.v) needs a stable,
non-null address per identity and a left inverse. It provides no right
to dereference those addresses. [The generated client](../examples/variadic_calls/Concrete.v)
uses these handles and the graph services to prove the exact pointer,
pending error and resulting world on either call. The body refinement
at the foreign call remains a premise.

### Keeping the first result across a second call

`client_method_repeated` calls the generated five-argument wrapper
twice on the same receiver and name. If the first result is null, it
immediately returns null. Otherwise it keeps that reference until
after the second call, releases it exactly once with `Py_DecRef` and
returns the second result.

The [general rule](../theories/Runtime/RepeatCall.v) asks for a fresh
precondition in every state that the first success can reach. The
[Iris proof](../theories/Iris/RepeatCall.v) preserves all input loans
and the second result through release of the first. That release can
run a finalizer, including when the second call raised. The
[generated client proof](../examples/variadic_calls/Proof.v) only
requires the name to stay a string, so the receiver's class and
method can change between calls.

In the [worked graph](../theories/Iris/StackRepeated.v) every success
returns the receiver. Its first result is always an extra reference.
The [C proof](../examples/variadic_calls/Repeated.v) therefore needs
just one live pointer for the branch test. It uses a
[release link](../theories/CAPI/HandleDrop.v) that removes one graph
root and defers collection. As with method dispatch, this link to the
foreign body is a premise. On success the caller gets its two input
loans and one additional receiver reference. On failure it gets the
input loans and the precise exception.

The native checks exercise this aliasing case and a separate object
returned only by the first call. In the latter case a weak reference
stays live inside the second callback, then the finalizer runs before
control returns to Python, including on the raising path.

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
receiver. The dynamic ObjArgs and formatted contracts support both stack sizes.
[The ObjArgs binding](../theories/CAPI/ArgumentStack.v) bounds the arity
so the pointer-array byte count fits the LP64 target. The formatted
contracts assume a valid, non-null canonical format and a typed fixed
import. The [C link theorems](../theories/CAPI/StackLink.v) derive the
formatted contracts
from the reader, constructors, buffer allocator, lookup, call and release
services and a proof of the concrete entry body. These are explicit
premises. The CPython observers test the behavior independently of the
[variadic projection](variadic.md).
