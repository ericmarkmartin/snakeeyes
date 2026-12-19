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

[ExtendedProgram](../theories/Runtime/ExtendedProgram.v) runs this
protocol with deterministic callbacks. Its
[function implementation](../theories/Runtime/InvocationProgram.v)
also supplies the ordinary profile, using the same constructor,
interpreter and release service. `ordinary_run` shows the two programs
agree on lookup followed by the simple invocation.

The [Iris implementation](../theories/Iris/ExtendedProgram.v) uses a
reserved object graph and exact external root counts. It checks every
successful object and raised exception against that pool. The interpreter
state records activation and allocator effects independently of the
graph. [RegisteredOutcome](../theories/Iris/RegisteredOutcome.v)
hides or exposes the external ledger for a chosen result convention.
[RegisteredNullable](../theories/Iris/RegisteredNullable.v) discharges a
returned reference exactly once, leaving the ledger and indicator alone
for either null result.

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

### One evaluator for both APIs

[ExtendedSurface](../theories/Runtime/ExtendedSurface.v) installs a
single callback program into a shared code evaluator. The surrounding
interpreter provides the frame environment, dictionary, mapping, layout
and closure facts. Resuming an existing frame still needs its own
implementation. [ExtendedRefinement](../theories/Runtime/ExtendedRefinement.v)
transports both protocols when individual services refine their contracts.

The [Iris implementation](../theories/Iris/ExtendedSurface.v) publishes
both entry points over the same registered graph. The extended input
adapter can resolve the argument slots from abstract handles. The logical
instance lends one root per slot and publishes a caller-owned result.
The [C projection](../examples/evaluation/ExtendedSurface.v) proves
`ordinary_equiv` with the previous ordinary evaluator and reuses its
client proof. The [layout example](../theories/Runtime/ExtendedLayout.v)
checks two code objects. One has three positional slots and a free variable.
The other has no free variables. Omitting the required closure for the
first code object fails the public entry condition.

### Aliases and partial failure

The [extended evaluator fixture](../theories/Runtime/ExtendedScene.v)
uses a pool of reserved labels and a callback history. Ten
[checked schedules](../theories/Runtime/ExtendedTrace.v) cover direct
invocation, keyword calls, tuple and function construction failures,
lookup failure, allocation failure, duplicate names and an evaluator
exception. Preparation checks the supplied name vector for repeats.
A duplicate skips dispatch, releases the function and names while
storage remains live, frees that storage, and releases defaults last.
All three releases observe the argument error.

[ExtendedInputs](../theories/Iris/ExtendedInputs.v) supplies one root per
populated argument slot, preserving duplicates. This is one choice of
caller resources. Other bindings can lend the same object repeatedly.
One label occurs in a positional argument, two keyword values and two
defaults. In [the generated client proof](../examples/evaluation/Failure.v),
`wp_duplicate_five` recovers all five ordinary roots at the API exit,
with a null result and pending error. `wp_no_storage` also returns null
and leaves a clear indicator. A successful alias return adds a sixth
root. A separate callback returns the defaults tuple itself, so one root
survives the runtime's release of that temporary. The
[graph run](../theories/Iris/ExtendedRun.v) also discharges the caller's
result reference.

The native test checks the repeated-value case on the pinned runtime.
It compares reference counts after leaving the exception handler and
collecting any retained traceback. Internal references from traceback
frames can outlive an API call. The graph fixture counts external roots
and the separate indicator. It leaves any internal traceback edges to
the supplied interpreter.

### Resolving the actual argument arrays

[ExtendedArguments](../theories/Runtime/ExtendedArguments.v) proves the
inverse of the interleaved keyword representation. An odd number of
cells cannot decode to a list of pairs. Equal names remain separate
entries in their original order. [ExtendedLoans](../theories/Iris/ExtendedLoans.v)
packs the three arrays and five individual handles using the same
loan protocol. It accepts independent handle representations, including
two different handles for the same object.

The [C adapter](../theories/CAPI/ExtendedLoans.v) uses the signed counts
to read the positionals, twice the keyword count and the defaults.
[ArrayLoan](../theories/CAPI/ArrayLoan.v) proves these accesses with
Caesium pointer loads. An empty array needs no load. The proof restores
the original words and their fractional memory permissions while
returning the resources for the objects in those cells. A runtime can
mutate those objects in the meantime.

[ExtendedTable](../theories/CAPI/ExtendedTable.v) supplies logical
handle resolution, an executable graph service and pointer publication.
[ArrayDispatch](../examples/evaluation/ArrayDispatch.v) proves each
fixture outcome using this composition. Running the generated C client
with these services also needs a proof that the foreign entry realizes
the assembly at admissible calls, the exception functions meet their
contracts, and pointers can be tested. The handle table alone supplies
no memory permissions.

### One loan for repeated slots

A caller can protect one occurrence of each object and mention it in
several positions. [ExtendedCoverage](../theories/Iris/ExtendedCoverage.v)
records an ordered list of protected occurrences alongside the runtime.
Each slot must identify an object in that list. Membership is reusable.
The underlying ownership remains linear until all callbacks and cleanup
have finished.

[ExtendedShared](../theories/Iris/ExtendedShared.v) proves that retaining
one root for each distinct identity gives the same callee outcome while
changing the initial ledger. The [C binding](../theories/CAPI/ExtendedCoverage.v)
separates the [argument words](../theories/CAPI/ExtendedLayout.v) from
these roots. Its [generated client proof](../examples/evaluation/Shared.v)
passes the same object through five slots with one initial reference.
Returning the object adds one separate reference. Rejecting a duplicate
key leaves the value and the key with one reference each.

### Overlapping arrays and writes after a call

The public array predicate hides its positive read fraction. A caller
that plans to update the cells needs to recover a full permission.
[ExtendedFraction](../theories/CAPI/ExtendedFraction.v) remembers one
fraction for each of the positional, keyword and default arrays.
[ExtendedStorage](../theories/CAPI/ExtendedStorage.v) proves this stronger
contract for the same adapter and derives the earlier service link by
forgetting the fractions. The implementing entry must support each
admissible split. [ExtendedCheck](../theories/CAPI/ExtendedCheck.v) keeps
all three permissions through the exception check and any report.

In [Prefix](../examples/evaluation/Prefix.v), the single positional
argument uses the first cell of the two defaults. Splitting the storage
lends half of the first cell for that argument and half of the entire
array for the defaults. The caller keeps the remaining half of the
second cell. [ArrayFraction](../theories/CAPI/ArrayFraction.v) proves
that all three pieces recombine exactly. This accounting is independent
of the number of protected object references.

`wp_rejected_then_store` starts with both keyword names protected. On
duplicate rejection, the client returns null with the arity exception
pending. Recovering full permissions lets the caller write the other
name into the third keyword cell. The proof treats that store as a
subsequent statement. Before making another call the caller still needs
to handle the pending exception. The native test exercises both entry
points with overlapping arrays, catches a duplicate error, updates that
cell and checks body failure and successful alias return. It verifies
the original pointer words and reference counts after each call.

## Null without an exception

In the pinned CPython 3.13.15 `Python/ceval.c`, the keyword branch of
`PyEval_EvalCodeEx` creates a names tuple and calls `PyMem_Malloc` for the
combined vector. If allocation fails the implementation goes directly to
cleanup without setting an exception. The call can return null with a
clear indicator. The `null_without_error` lemma traces that outcome to a
failed allocation with nonempty keywords. `wp_positional` recovers the
usual strong-result-or-exception rule when there are no keywords.

This behavior is specific to the pinned implementation. The optional
`examples/evaluation/probe.c` wraps the Mem-domain allocator in a fresh
interpreter. For each client it refuses the single-pointer allocation,
restores the allocator, and checks the result and the indicator.

### A client that requires an exception

`client_checked_extended` calls `PyEval_EvalCodeEx` once. On success it
returns that same reference. On a null result it calls `PyErr_Occurred`
and preserves any pending exception. Only a null result with a clear
indicator calls `PyErr_NoMemory`. The probe observes `MemoryError` for
this checked call. The ordinary native suite also checks the identity of
a previously raised exception and the lifetime of the aliased arguments.

[RequiredResult](../theories/Runtime/RequiredResult.v) proves when a
nullable operation keeps its original result and when it delegates to
an error reporter. The [Iris rule](../theories/Iris/RequiredResult.v)
checks both pointer tests and the indicator loan, with separate bindings
for the original operation, probe and reporter. The
[C rule](../theories/CAPI/RequiredResult.v) uses the same
[stack and branch proofs](../theories/CAPI/OptionalBranches.v) as
status-returning wrappers. It accounts for the saved return value and
all eleven arguments of this call.

The [client proof](../examples/evaluation/Checked.v) applies that rule
to the shared evaluator. In the allocation-failure schedule the reporter
starts *after* releasing the names tuple and the defaults tuple. It sees
any changes made by their finalizers. The general
[`PyErr_NoMemory` contract](../theories/Runtime/Errors.v) also admits an
exception while constructing the diagnostic. The proof therefore returns
the actual pending exception and the reporter's final state.

### Accounting for the reporter

[RequiredLedger](../theories/Runtime/RequiredLedger.v) shows that a
reporter preserving the ordinary root multiset leaves the caller with
exactly the occurrences it would get from the original operation. On a
clear miss the new exception occupies the indicator.
[RequiredLogical](../theories/Iris/RequiredLogical.v) publishes the
optional result, tests it, probes the indicator on null, and calls the
reporter only on a clear miss. [RegisteredRequired](../theories/Iris/RegisteredRequired.v)
runs the same protocol over counted object storage.

[CheckedProgram](../theories/Iris/CheckedProgram.v) instantiates this
wrapper with the extended evaluator. The
[fixture](../theories/Runtime/CheckedTrace.v) selects a preallocated
error for each failed reservation. The [counted C client](../examples/evaluation/CheckedLedger.v)
assumes this stronger service contract. Its `wp_failed_graph` proof
instantiates the runtime resource itself with the graph. The five
occurrences of the aliased value remain with the caller. The indicator
owns the only occurrence of the error. A separate
[Iris execution](../theories/Iris/CheckedExample.v) constructs and runs
the logical services. A concrete interpreter must still verify the C
entries and their pointer representation.

### Observing the class and taking the instance

[EvaluationErrors](../theories/Runtime/EvaluationErrors.v) gives the
allocation, argument, body, lookup and construction errors distinct
classes in a finite heap. [ExtendedPool](../theories/Iris/ExtendedPool.v)
proves that the callbacks remain supported when all their reserved
identities survive this change. The heap is closed. Its five classes
model identity and the class edges needed by these services.

[RegisteredProbe](../theories/Iris/RegisteredProbe.v) reads the pending
instance from the callback state and its class from the object heap.
Both reads restore the original state and multiset. Taking the exception
moves that instance from the indicator to the ordinary ledger. The next
probe observes a clear indicator. [ExtendedDiagnostics](../theories/Iris/ExtendedDiagnostics.v)
executes this sequence for the allocation miss and duplicate-name error.
Each case starts from the protected argument list and reaches its own
class and instance.

The [foreign link](../theories/CAPI/ProbeLink.v) connects each logical
read, report or transfer to the corresponding C call and supplies any
required pointer test. [ExtendedReporter](../theories/CAPI/ExtendedReporter.v)
uses these links to prove the checked client's postcondition. The
[caller proof](../examples/evaluation/Reporter.v) then invokes
`PyErr_Occurred`, `PyErr_GetRaisedException` and `PyErr_Occurred`
again. Those three later calls appear in the postcondition, outside
the generated client. Only the getter returns an owned reference.
The CPython probe checks the class, exact instance type and clear
indicator after both a forced allocation miss and duplicate rejection.

### Taking the exception and closing the last reference

[CaptureSweep](../theories/Iris/CaptureSweep.v) proves that transferring
the pending exception to a caller reference leaves the reachable objects
unchanged. A sweep just before the transfer and a sweep just after it
produce the same postcondition. After capture, either outcome holds one
caller reference. Dropping it allows another sweep with just the previous
roots and a clear indicator.

The [example](../theories/Iris/CheckedSweep.v) separates a value still
present in the argument arrays from a temporary returned as the only
reference to the defaults tuple. It also checks the difference between
a single captured error and one protected by a separate reserve root.
These are reachability statements about the fixture. A runtime with
traceback edges, active interpreter reserves or other internal roots
must account for them in its own graph.

[CountedReply](../theories/CAPI/CountedReply.v) splits the graph
occurrence from the C address and permission to test it. The
[client continuation](../examples/evaluation/CheckedGraph.v) uses the
graph in the API postcondition to justify a later transfer and sweep.
The C client itself leaves errors pending. The logical continuation
carries no authority to dereference a pointer after retirement.

### Saving the first exception across a retry

[`client_retry_keywords`](../examples/evaluation/evaluation.c) calls
`client_checked_extended` with one positional argument, two defaults
and two keyword pairs. It uses the first default as the positional
argument. An immediate success leaves the names and the caller's
output cell untouched. On failure the client takes the exception
into that cell, replaces the second name and makes one more checked
call. The caller provides an empty output cell and protects the
replacement name, even when it is absent from the first vector.

This client retries **every failure**. A body that already ran can run
again. The client is a test of ownership and reentry, and applications
that require at most one execution should choose a narrower policy.
The [rule](../theories/Iris/RetryCapture.v) runs the second request
with the world left by the first call and the exception transfer.
[RegisteredRetry](../theories/Iris/RegisteredRetry.v) keeps the saved
reference separate from a successful return or a new pending exception.
It proves that closing the cell first and then any returned reference
restores the initial ordinary root counts.

The [generated proof](../examples/evaluation/Retry.v) uses the
[argument plan](../theories/CAPI/ArgumentPlan.v) for constants and
repeated arguments and [pointer writes](../theories/CAPI/PointerWrite.v)
for the two stores. It assumes physical links for the evaluator and
exception APIs. Both calls restore the shared arrays and their protective
roots. The proof covers an immediate hit even when the proposed
replacement would introduce a duplicate. It also covers a corrected
name, a returned defaults tuple, a new failure after correction, the
same exception raised twice and transient or persistent vector allocation
failure. In the transient case the [scenario](../theories/Runtime/RetryScene.v)
records cleanup of the two allocated tuples before the reporter makes
capacity available for the second attempt.

The [counts](../theories/Iris/RetryExample.v) distinguish one saved
occurrence from a second occurrence in the indicator, even when both
refer to the same exception. The continuation after the generated
client can consume the saved occurrence while leaving the other pending.
The output cell then has writable storage without any permission to use
the old pointer. The [native tests](../examples/evaluation/check_evaluation.py)
observe the saved address in the second body, exercise both identical
and different exceptions and check reference counts after cleanup.
The CPython probe refuses one or both three-pointer vectors and checks
that releasing a saved `MemoryError` preserves a pending one. The
logical reporter uses a reserved error. The native test makes no
assumption about the identity of successive `MemoryError` instances.

### Collecting after a retry

[RootRelease](../theories/Runtime/RootRelease.v) proves that when only
roots are removed, a sweep before the removal and one after it leave
the same heap as a single sweep at the end. The second sweep retires
exactly those records that were reachable from the first root set and
lost their last path. The [Iris rule](../theories/Iris/RootRelease.v)
combines the two sets of retirement facts and preserves the ability to
probe the class of the pending exception. This rule requires that the
surviving records stay unchanged. A finalizer that edits edges or
resurrects an object requires a fresh reachability argument.

[RetrySweep](../theories/Iris/RetrySweep.v) applies this rule to closing
the saved occurrence. When the same instance is pending a second time,
nothing else becomes unreachable. A different pending exception can
also keep the saved instance alive through a strong edge. In the
[finite example](../theories/Iris/RetryCollection.v) there is no such
edge, and releasing the name error after a body error makes both the
name error and its class collectible. An interpreter holding its own
reference to a class would retain that class.

The [C continuation](../examples/evaluation/Collected.v) starts from
the generated client's postcondition. After the caller supplies the
record permissions for collection, it receives the now writable output
cell and uses the linked `PyErr_Occurred` to read the body error's
class. The probe runs after collection. The client itself never uses
the released pointer.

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
