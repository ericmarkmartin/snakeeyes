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

[EvalBinding](../theories/Iris/EvalBinding.v) proves that the ordinary
Iris contract and the staged version agree under the same argument
conditions. The [C projection](../theories/CAPI/EvalBinding.v) preserves
the original pointer arguments. The generated [client](../examples/evaluation/Stages.v)
can recover the exact state and root balance from the counted profile.
An independent graph run starts with just the
[input references](../theories/Iris/EvalInputs.v). Null locals needs
no extra root. Explicitly passing globals a second time requires the
additional loan even though it names the same object.

[EvalSurface](../theories/Runtime/EvalSurface.v) builds a partial
evaluator for ordinary calls from deterministic callbacks and the
surrounding frame services. Its `eval_code` outcomes are exactly the
callback outcomes. It accepts empty argument setup, fresh dispatch
with flag zero and a clear indicator. It supplies no extended calls
or resumptions of existing frames.

[EvalExport](../theories/Iris/EvalExport.v) binds code, globals and
optional locals as independent loans and publishes a new result
reference. Together these give a
[realizable graph implementation](../theories/Iris/EvalSurface.v)
of the public Iris contract. The
[C proof](../examples/evaluation/Surface.v) obtains the same result
and state from a C service meeting the public contract. Its graph
run is independent of the C service's representation of objects.

## Callback and lifetime examples

[EvalScene](../theories/Runtime/EvalScene.v) and
[EvalTrace](../theories/Runtime/EvalTrace.v) give thirteen executable
schedules with independent predictions of the returned object or
exception, final state and ordered events. An equality callback installs a
module while looking up `__builtins__`. Projecting the module's dictionary
before this callback would choose the old marker. The temporary function
keeps the new selection when the body removes the module from globals.
The native test uses a key with the same hash as `"__builtins__"`, a
fresh module and a weak reference to its marker. It checks that the marker
reaches the caller, then disappears after the caller drops the result.

The [Iris instance](../theories/Iris/EvalExample.v) covers all inputs of
these services. They use a fixed set of reserved identities and abstract
callbacks for the body, lookup and activation. The case returning the
temporary function exercises alias accounting within this model. It
does not claim a direct Python expression for finding that function.

[RegisteredSweep](../theories/Iris/RegisteredSweep.v) uses the caller's
reference multiset and the indicator to trace a complete graph at a
service boundary. [EvalSweep](../theories/Iris/EvalSweep.v) instantiates
it after evaluation. There are no external edges to the marker at this
point. Reclaiming the temporary function and the selected dictionary
leaves the result alive. Returning the marker root permits a second sweep
to reclaim it. If the reply is an exception, the indicator retains it.
If the reply aliases the code input, the caller's original reference
survives. This proof concerns the graph at return. It neither sweeps
during activation nor fixes a CPython collection schedule.

[Cases](../examples/evaluation/Cases.v) applies the public C contract to
the generated `client_eval`. It proves the selected marker is owned,
the globals alias yields another reference, and failure to bind an
argument releases the function with the original exception pending.
The graph run is independent and carries its own marker root through
the first sweep. Its release rule consumes only that logical root.

## Extended argument setup

[ExtendedStages](../theories/Runtime/ExtendedStages.v) splits the extended
operation into defaults conversion, builtins lookup, optional keyword setup,
and [invocation](../theories/Runtime/EvalInvocation.v). The defaults tuple
exists even with zero defaults. A lookup error drops it immediately. Calls
without keywords pass the original positional arguments to invocation and
skip names allocation. Both branches use the same function constructor,
activation preparation and dispatch. The ordinary entry uses this invocation
protocol with no defaults tuple.

The [Iris services](../theories/Iris/ExtendedStages.v) share the same
release operation for all three temporary references. The builtins loan
supplies what the function constructor needs after keyword setup. A runtime
that can re-enter during allocation must justify that use in the new world.
The caller retains each input loan. Activation ownership transfers to the
evaluator on dispatch. After dispatch or a preparation error, cleanup
releases the function first, the optional names tuple next, then any
temporary vector, then the defaults tuple.

`ExtendedStages.agrees` proves both directions against `eval_extended`.
`ExtendedStages.silent_failure` characterizes a null result with a clear
indicator through the exact lookup, allocation and cleanup steps. The
[counted proof](../theories/Runtime/ExtendedLedger.v) works for arbitrary
callback relations respecting the stage contracts. It covers aliases
among the caller, the temporaries and the result.

## Keyword vector lifetime

[ExtendedVector](../theories/Runtime/ExtendedVector.v) separates creating
the names tuple, reserving the combined vector and installing its contents.
Its `agrees` theorem recovers exactly the keyword branch of
`Evaluation.extended_body`. Tuples are owned objects. The temporary
vector carries borrowed values, with each positional entry before every
keyword value. Filling the names tuple must account for the new references
to its keys inside the runtime. The external ledger counts the tuple once
and counts none of its internal edges as caller roots.

[The Iris binding](../theories/Iris/ExtendedVector.v) gives the evaluator
the tuple reference and a separate storage resource indexed by the vector
length. A failed reserve skips both filling and evaluation. Cleanup then
releases the unfilled tuple and has no storage resource to surrender.
After a successful reserve the evaluator can return or raise. Either
way the tuple is released **before** freeing the vector, with the same
pending exception throughout. Effects of that release are visible to the
free operation. The pinned implementation also calls `PyMem_Free(NULL)`
when no buffer exists. This profile assumes no observable effect in that
case.

[ExtendedVectorProgram](../theories/Runtime/ExtendedVectorProgram.v)
implements these stages with supplied callbacks. Its
[registered binding](../theories/Iris/ExtendedVectorProgram.v)
records allocator and tuple effects in the callback state and supplies
no C byte permissions. It checks object labels against a reserved pool.
`exact_counted` preserves the caller's exact multiset, adding only a
returned object occurrence. An exception occupies the separate indicator.

## Checked extended clients

[EncodedResult](../theories/Iris/EncodedResult.v) packages the evidence
linking a logical outcome to a returned value. The evidence can include
a fresh ownership obligation. Multiple logical outcomes can share one
representation. For ordinary object returns, `owned_run` recovers the
existing ownership rule.

[ExtendedBinding](../theories/Iris/ExtendedBinding.v) proves equivalence
between the extended Iris contract and the staged rule under its original
shape and count checks. The [C projection](../theories/CAPI/ExtendedBinding.v)
keeps all eleven arguments. The [generated forwarder](../examples/evaluation/Proof.v)
has a proof for arbitrary compatible stages plus its original specialized
theorem. [The counted client](../examples/evaluation/Extended.v) recovers
the borrowed argument resources on all exits. Its result tracks the
actual callback outcome, even when the caller cannot predict whether an
evaluator hook will succeed. Only a non-null return needs a new object
reference.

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
