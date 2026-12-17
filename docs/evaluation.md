# Code and frame evaluation

These four Limited API entry points assume an initialized interpreter and
an attached thread. The model gives code objects a checked shape and leaves
the execution of their instructions to the selected evaluator. A binding
can supply a known callback contract or allow arbitrary re-entry. No Python
source or bytecode semantics are assumed.

## Evaluating code

`PyEval_EvalCode` and `PyEval_EvalCodeEx` require a code object, dictionary
globals, and either a locals mapping or a null pointer. Null selects the
globals object as the locals mapping. The runtime reads `__builtins__` in
globals and propagates lookup errors, including errors from equality on a
colliding key. A module contributes its dictionary. A missing key selects
the builtins of the current frame or interpreter, as in the
[frame scope rules](frame-scopes.md).

The runtime constructs a function, pushes an activation and initializes
its arguments. It then invokes the evaluator with flag zero and a clear
indicator. The temporary function is released on both exits. The
`evaluated` lemma exposes each intermediate state on success. Argument
binding failures, hooks, bytecode effects, and finalizers remain obligations
for a concrete runtime. The contracts preserve caller references and
storage while allowing object contents to change.

The extended entry receives a positional array, an alternating keyword
name and value array, an array of positional defaults, optional keyword
defaults, and an optional closure. The closure must contain the right number
of cells. Defaults must fit the positional slots. The C binding checks the
three signed counts against the logical lists and bounds the signed index
arithmetic in `Python/ceval.c`. Its [pointer array](../theories/CAPI/PointerArray.v)
predicate separates fractional storage permissions from the lifetime of
each object. Zero-length arrays permit null pointers. The `keyword_repacked`
lemma relates the alternating input to the existing vector argument model,
including the value offset after all positionals.

## Builtins, functions and activations

[EvalBuiltins](../theories/Runtime/EvalBuiltins.v) reads the result of
the globals lookup before selecting a module dictionary or falling
back to the current builtins. Selection sees the state *after* any
equality callbacks. This reflects `_PyEval_BuiltinsFromGlobals` in
`Objects/frameobject.c` in the pinned CPython source.

[EvalStages](../theories/Runtime/EvalStages.v) separates ordinary
`PyEval_EvalCode` into these steps. Its projection is equivalent to
the existing evaluation relation.

| Result of a step | What the next step receives |
| --- | --- |
| Builtins lookup | A borrowed builtins reference |
| Function construction | A strong reference to the temporary function |
| Frame preparation | A private activation for the evaluator |
| Dispatch | An owned result or a pending exception |

The [Iris proof](../theories/Iris/EvalStages.v) lets construction consume
the builtins loan and lets dispatch consume the activation. Failure
during lookup or construction requires no function release. Failure
during preparation or dispatch releases the temporary while preserving
the pending exception. The same release follows successful dispatch.

[EvalProgram](../theories/Runtime/EvalProgram.v) supplies a deterministic
implementation with external callback bodies. Its
[graph binding](../theories/Iris/EvalProgram.v) checks that the builtins
label is live in the reserved pool, which grants no storage permission.
It tracks the function and result as distinct root occurrences even
when they share an identity. An error leaves the ordinary root multiset
unchanged and occupies the exception indicator. The reference to the
function is live for the entire activation, including cleanup internal
to the supplied evaluator.

## Null without an exception

In the pinned CPython 3.13.15 `Python/ceval.c`, the keyword branch of
`PyEval_EvalCodeEx` creates a names tuple and calls `PyMem_Malloc` for the
combined vector. If allocation fails the implementation goes directly to
cleanup without setting an exception. The call can return null with a
clear indicator. The `null_without_error` lemma traces that outcome to a
failed allocation with nonempty keywords. `wp_positional` recovers the
usual strong-result-or-exception rule when there are no keywords.

This behavior is specific to the pinned implementation. The optional
`examples/evaluation/probe.c` wraps the Mem-domain allocator for one call
in a fresh interpreter, declines the single-pointer allocation, then
restores the allocator and checks both the result and the indicator.

## Evaluating an existing frame

`PyEval_EvalFrame` and `PyEval_EvalFrameEx` use the same evaluator dispatch
point as code evaluation. The binding must justify permission to enter
the exact activation, with this flag and indicator. Owning a frame object,
obtaining a current frame via reflection, or seeing a suspended generator
alone cannot supply that permission. The default CPython evaluator also
needs correctly prepared stack, ownership and exception state. The modeled
profile requires a clear indicator at zero and a pending exception for a
nonzero throw flag. The exact integer is passed through to the evaluator.

`wp_resume` proves that forwarding zero to the extended entry implements
the plain frame contract. The optional probe installs an observing evaluator
hook and verifies frame identity, zero forwarding and exception injection
with flag 7. The hook never executes instructions on the test frame.

## Tests and clients

The ordinary native suite covers code evaluation, mapping selection, a
failing builtins lookup, closure cells, positional and keyword defaults,
argument errors and error capture. The generated `client_capture` proof
returns an owned result or the owned exception from
`PyErr_GetRaisedException`, with the indicator clear in either case.

The probe uses CPython-specific headers for its runtime hooks. It is run
separately from the Stable ABI symbol check. The client translation unit
always selects the Limited API.

```sh
nix develop -c bash -ec '
  d=examples/evaluation
  out=$(mktemp -d)
  cc -std=c11 -Wall -Wextra $(python3-config --includes) \
     "$d/evaluation.c" "$d/probe.c" $(python3-config --embed --ldflags) -o "$out/probe"
  "$out/probe"
'
```
