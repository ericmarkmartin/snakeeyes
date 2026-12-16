# Calling Python and native code

A call starts with a callable object and an ordered list of argument
objects. An [expression](palladium.md#returning-an-expression) evaluates
the callable first, evaluates the arguments from left to right, then
dispatches in the world those evaluations produced. A local called
`echo` can refer to any object. Evidence about that object lets a proof
specialize its behavior.

## The shared boundary

[Runtime.Interop](../theories/Runtime/Interop.v) separates resolution
from entering a Python frame, a native entry, or an implementation of
other calls. The latter can include a callable instance or an arity
error. The relation records the final world together with a returned
object identity or a raised exception. It leaves the runtime free to
choose its representations of frames, addresses and reference counts.

[Iris.Interop](../theories/Iris/Interop.v) uses the same
[call contract](../theories/Iris/ItemCalls.v) for all three cases.
The caller lends one reference for the callable and for each argument
occurrence. It gets every loan back on either exit.

| Exit | Returned ownership | Interpreter state |
| --- | --- | --- |
| `Returned y` | One additional reference to `y`, even when it aliases an input | Final world with a clear indicator |
| `Raised e` | No result reference | Final world with `e` pending |

The resources can be logical roots or a runtime-specific interpretation
of ownership. The state also carries the resources behind a pending
exception. A call can mutate any state allowed by its contract, including
on an exceptional exit.

`link_recursive` uses Iris's Löb rule. Each body may assume the linked
call contract under one later modality. Its proof must cross a guarded
step before it can use that contract. This permits nested calls without
a bound on stack depth. The theorem gives partial correctness. It
does not imply that a recursive call terminates.

## Two one-argument extensions

[NativeExamples.v](../theories/Runtime/NativeExamples.v) defines a
registry for two functions and arbitrary Python frames. Only a
one-argument call can select either native body. A separate fallback
handles incorrect arities. The same registry supplies the
[expression semantics](../theories/Palladium/ExpressionCalls.v)
and the [native entry proofs](../examples/c_functions/Interop.v).

```python
def use_echo(echo, x):
    return echo(x)

def use_relay(relay, x):
    return relay(x)
```

For both examples the checked lowering reads locals 0 and 1, invokes
the first with one argument, then returns the result. The name
spelling has no effect on the emitted call. The source examples stand
for named Palladium expressions. Parsing the Python text is outside
these proofs.

* In `compiled_echo`, the selected implementation is `Echo`. Every
  execution returns the input identity and leaves the world unchanged.
  The theorem also constructs a terminating execution. The generated
  [C body](../examples/c_functions/c_functions.c) calls `Py_IncRef`.
  [`wp_echo`](../examples/c_functions/Proof.v) checks that it returns
  a separately owned reference. The caller can release either reference
  while keeping the other.
* In `compiled_relay`, the selected implementation is `Relay`, and
  `x` selects a Python frame. Safety requires progress and covers
  **every** result and final world of that frame. `relay_exit` proves
  the corresponding equivalence for individual executions, including
  mutations followed by an exception. The generated `client_relay`
  invokes `PyObject_CallNoArgs` on the borrowed argument.
  [`wp_relay`](../examples/c_functions/Proof.v) uses the step into the C function to discharge the later modality.

## What is linked

[The generic native binding](../theories/Iris/NativeCall.v) opens the
argument loan and adopts the returned reference. Its
[Caesium specialization](../theories/CAPI/Interop.v) supplies the
actual pointer representation and calling convention. The example
uses an unbound `METH_O` function with a null self parameter.

[`link_callbacks`](../examples/c_functions/Interop.v) combines the two
C bodies with parameterized frames. It requires a resolver, proofs for
the frames and fallback, the reference-increment contract, and a runtime
bridge to the no-argument public API. The bridge must implement that API
using the linked contract, with matching behavior on all exits. A runtime
with extra failures must model them before applying this specialization.

The expression theorems concern executions of the Palladium machine.
The linked theorem concerns Iris contracts for calls. Executing a
single small-step program that switches between Palladium and Caesium
still requires a semantics for transferring control and a proof for
the runtime bridge. The [native test](../examples/c_functions/check_c_functions.py)
separately runs nested Python and C calls in CPython, checking alias
counts, mutations and exception identity.
