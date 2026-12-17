# Compiling expressions through the Limited API

`Py_CompileString` accepts two NUL-terminated byte strings and a start
symbol. Its contract preserves both read fractions. It returns a strong
reference to a top-level code object or null with an exception. Source
bytes remain opaque to the logic. The filename uses the shared filesystem
decoder, so it need not be a valid UTF-8 string.

The model follows CPython 3.13.15 `Python/pythonrun.c`,
`Parser/peg_api.c` and `Python/symtable.c`. Filename decoding precedes start
validation. For a recognized start the runtime allocates an arena, issues
the `compile` audit event, parses, and attempts code generation. The model
orders cleanup of the arena and the decoded filename on both exits.
Parsing, code generation and audit callbacks can change the world or
raise exceptions.

| Start in `Include/compile.h` | Value | Result for valid input |
| --- | --- | --- |
| `Py_single_input` | 256 | Interactive code |
| `Py_file_input` | 257 | Module code |
| `Py_eval_input` | 258 | Expression code |
| `Py_func_type_input` | 345 | Parser accepts signatures, then the compiler rejects them |

The last case matters because this entry always uses default flags.
It cannot request an AST-only result. In the pinned runtime, a well-formed
signature reaches a `RuntimeError`, while a malformed signature can raise
`SyntaxError` during parsing. A start outside this table takes the invalid
start path after successful filename decoding. The proof rules guarantee
failure for both a signature and an unknown start while retaining earlier
failures.

## A compile-and-run client

`wp_run` proves the generated body of `client_run`. It branches on the
compiler result, calls `PyEval_EvalCode` with null locals on success, and
releases the temporary code even if evaluation raises. The proof recovers
both C strings, the borrowed globals argument, and the strong result or
pending exception. The `accepted` lemma connects the code object's filename
to the decoded filename and supplies the zero-argument, zero-free-variable
shape required by [evaluation](evaluation.md). The caller must show that
the globals object remains a valid dictionary mapping across a successful
compilation. Contents may change during the audit event.

[ExpressionRun](../theories/Runtime/ExpressionRun.v) projects the full
contracts to the two calls at these fixed arguments. The admission
condition is checked in the state left by compilation. A failed compile
never calls the evaluator or consumes a code reference.
[ScopedOutcome](../theories/Runtime/ScopedOutcome.v) states which releases
remain in each case and is also used by module publication.

The [Iris rule](../theories/Iris/ExpressionRun.v) combines a compiler
for expression input with a [conditional operation](../theories/Iris/GuardedUnary.v)
on the code and globals. The [C adapter](../theories/CAPI/ExpressionRun.v)
supplies null locals. The [client proof](../examples/compilation/Proof.v)
uses the same pointer test and result-saving rules as other temporary
references. Its `wp_run_dispatch` lemma accepts just these specialized
services. The original `wp_run` follows by projecting the public APIs.

Native checks cover all start modes, filesystem decoding, source encoding
cookies, C-string truncation, audit rejection and both error branches.
A weak reference to the executing code object checks that the temporary
strong reference has been released.

## One contract for the complete client

[ExpressionStages](../theories/Runtime/ExpressionStages.v) joins the
compiler stages to the evaluator stages. It proves refinement from the
stage contracts and the code certificate, and accounts for roots across
both calls. [ExpressionProgram](../theories/Runtime/ExpressionProgram.v)
executes the resulting profile. An ordinary error preserves the caller's
root multiset and installs the pending exception. Success adds exactly
one occurrence, including when the evaluator returns the code itself.
The validity check can inspect the temporary code occurrence while the
evaluator is running.

[ExpressionClient](../theories/Iris/ExpressionClient.v) packages the
argument loans, admission condition, result and final world. This
contract has two implementations.

* [The C proof](../examples/compilation/Execution.v) checks the generated
  `client_run` against either the specialized service contracts or the
  full compiler and evaluator APIs. The
  [binding equivalence](../theories/CAPI/ExpressionClient.v) recovers the
  original weakest precondition, including the two string fractions.
* [The graph proof](../theories/Iris/ExpressionProgram.v) composes
  realizable [stage bindings](../theories/Iris/ExpressionStages.v).
  [ExpressionExport](../theories/Iris/ExpressionExport.v) accepts
  separate string and object handle decoders, loans globals to the
  evaluator along with the newly produced code, and publishes the
  answer after the temporary code reference is released.

`wp_both` recovers the same exact result and callback state from the C
and graph runs. The graph starts with one globals reference. The C
caller may have additional references, and the proof preserves them.
The C services are assumed to satisfy their respective contracts. The
graph proof makes no claim about a concrete CPython allocator or parser.

## Partial initialization and ownership

[CompilerStages](../theories/Runtime/CompilerStages.v) factors the
recognized-start case into two nested lifetimes. The outer one owns
the decoded filename. The inner one owns the parser arena. Both
release actions observe the pending error and can update callback state.

| Failure | Remaining cleanup |
| --- | --- |
| Filename decode | None |
| Arena allocation | Release the filename |
| Audit, parsing, or emission | Free the arena, then release the filename |

A successful call also runs both cleanup actions before returning the
code. The [Iris contract](../theories/Iris/CompilerStages.v) lends the
arena ticket to audit, parse and emit. Emission consumes any private
syntax-tree resource even on failure. This contract works with linear
tickets and caller-supplied string storage.

[CompilerProgram](../theories/Runtime/CompilerProgram.v) supplies an
executable model for one selected start. Its arena and tree belong to
callback state. The [graph binding](../theories/Iris/CompilerProgram.v)
tracks ordinary ownership separately from the indicator. A successful
compile leaves one additional root for the code object. A failure
restores the entire ordinary input multiset. This also holds when the
filename, code or pending exception share an identity.

The compiler stages are external services here. To recover the original
public contract, each must refine the corresponding primitive and the
final code must satisfy `CompilerStages.certificate`. This checks the
code shape and connects the filename after both cleanups to the string
observed immediately after decoding. The proofs cover composition,
ownership and cleanup. They leave correctness of parsing and code
generation to the supplied runtime.

## One implementation for all starts

[CompilerModes](../theories/Runtime/CompilerModes.v) selects a set of
services for each start value. The reservation step first checks the
start. An unknown value therefore still decodes the filename and
can fail during decoding. A successful decode followed by an invalid
start releases the name without allocating an arena or invoking the
audit hook. A signature uses the normal parser, then calls a dedicated
error handler if parsing succeeds. Neither route can return code.

The [Iris dispatcher](../theories/Iris/CompilerModes.v) uses a pure
selector and a separate binding for each mode. The
[graph instance](../theories/Iris/CompilerAgreement.v) publishes handles
through the [two-input binding](../theories/Iris/PairExport.v), preserving
the independent loans on source and filename. [CompilerAgreement](../theories/Runtime/CompilerAgreement.v)
requires implementation evidence for every stage and the rejected
start error. [CodeCertificate](../theories/Runtime/CodeCertificate.v)
lets an implementation prove the shape and filename at successful
emission, then show that both cleanup steps preserve that evidence.

The [C adapter](../theories/CAPI/CompilerModes.v) accepts the same
start values as the original specification. The generated
[client](../examples/compilation/Modes.v) proves exact callback outcomes
and reference balances given services satisfying the counted profile.
Its `wp_rejected` theorem applies with no success hypothesis on decoding,
audit or parsing. For a signature or unknown start it returns a null
pointer, the actual pending exception and the complete original
ordinary root multiset. The logical dispatcher also accepts Caesium
integer selectors while leaving pointers and memory to the C binding.

## Compiler traces and ownership

[CompilerScene](../theories/Runtime/CompilerScene.v) supplies a small
deterministic service fixture. Its filename table handles ASCII and
a standalone byte 0xff by surrogateescape. A private tree token
carries the source. An explicit fault setting determines whether an
external stage raises. The [trace table](../theories/Runtime/CompilerTrace.v)
checks thirteen schedules covering all starts, a shared input buffer,
distinct failure stages and exact cleanup order. Each successful
schedule checks the decoded spelling still attached to the code after
retirement of the filename.

The [Iris execution](../theories/Iris/CompilerExample.v) starts with a
closed graph of reserved logical identities and no ordinary roots.
On success, `retained` gives a separate code root. The `closed` proof
consumes that occurrence. Both resolutions end with no outstanding
temporary roots, and an error keeps the pending exception. Closing
a root models a release callback without requiring physical memory
to have been reclaimed.

The [generated C cases](../examples/compilation/Cases.v) combine this
independent graph run with a C service satisfying the same schedule.
The graph closes its copy while the C caller keeps its own returned
reference. `wp_shared` splits a single fractional string permission
for the two arguments and reassembles it on return. The
[native cases](../examples/compilation/check_compilation.py) overwrite
the caller's buffer after compilation and check the code's retained
filename. They also check which invalid starts reach the audit hook
and the identity of a raised hook exception. Allocation failures are
exercised in the logical model.

## Matching the public compiler

[CompilerSurface](../theories/Runtime/CompilerSurface.v) constructs an
ordinary compiler model from deterministic services, a filename view
and an evaluator. The source recovered from a private tree must suffice
for both code generation and signature rejection. Decoding must expose
a valid string, and the evaluator must use the same reference release.
Together with the code certificate these conditions give both directions
of the behavior relation for every start, including an unknown one.
The [Iris equivalence](../theories/Iris/CompilerSurface.v) preserves the
original resources in both directions.

[CompilerFixture](../theories/Runtime/CompilerFixture.v) proves these
conditions for the trace services. In particular the code record
stores its own spelling when emitted. Both arena cleanup and filename
retirement preserve this record. [EvaluatorFields](../theories/Runtime/EvaluatorFields.v)
provides the shape and release operations while leaving the rest of
the evaluator parameterized.

The fixture's `certified_metadata` theorem depends only on its compiler
state. [EffectProjection](../theories/Runtime/EffectProjection.v) and
[CompilerProjection](../theories/Runtime/CompilerProjection.v) transport
that certificate when compiling inside a larger world. Each stage must
agree on the result and the compiler's projected state, including both
cleanup callbacks. This leaves an audit hook free to update globals.
[RegisteredProjection](../theories/Iris/RegisteredProjection.v) separately
checks that every object and exception identity used by these services
is available in the containing heap. It does not transfer root ownership
between heaps.

In [Fixture](../examples/compilation/Fixture.v), `wp_trace` recovers
the exact result and state of each case from the ordinary public
compiler contract. `graph_service` establishes that contract for a
realizable graph implementation with logical string and object handles.
The C client still requires a C service meeting the contract. This
instance covers the single-compile schedules and their private state,
with external choices for decoding, parsing and generation.

## Joined compiler and evaluator

[ExpressionSurface](../theories/Runtime/ExpressionSurface.v) uses the
same evaluator for the code certificate, the actual evaluation and
reference release. It proves the complete public execution relation
equivalent to its deterministic runner. Its admission lemma reduces the
caller obligation to dictionary and mapping evidence in the world after
successful compilation. The code certificate already provides the layout.
The [Iris equivalence](../theories/Iris/ExpressionSurface.v) keeps this
condition and every resource in both directions.

[Surface](../examples/compilation/Surface.v) computes the exact answer
of the generated C client from these public contracts. Three additional
native checks exercise the boundaries. A callback returns the running
code object, which outlives the client's temporary reference until the
caller drops the result. A raised exception keeps the code alive through
its traceback until the error is released. A compile audit hook installs
a builtins module that the body evicts while retaining a selected marker.
The checks use weak references and a collection at each observation.

## End-to-end lifetime examples

[ExpressionScene](../theories/Runtime/ExpressionScene.v) combines the
compiler and evaluator fixtures. It reuses the detached compiler
certificate while an audit hook writes to the evaluator's globals.
[ExpressionTrace](../theories/Runtime/ExpressionTrace.v) predicts eleven
outcomes and their event histories separately from the runner. A failed
decoder, arena reservation, audit, parse or emit cannot reach evaluation.
A failed builtins lookup or function allocation drops the code alone.
A body exception reaches both the function drop and the subsequent code
drop with the same error pending.

[ExpressionGraph](../theories/Runtime/ExpressionGraph.v) uses a one-shot
pool of reserved identities. Its edges describe the graph on return.
The code owns a filename edge. The body error points to a traceback,
which reaches a frame containing code and globals. A
[finite coverage check](../theories/Runtime/GraphCoverage.v) validates
the identities used by the original service proofs. The graph has no
outside references beyond those stated by the example. No sweep runs
during activation, and these examples do not implement CPython frame
allocation, bytecode execution or its garbage collector.

[Examples](../examples/compilation/Examples.v) checks the generated
client against the public APIs for every schedule. The independent
[graph run](../theories/Iris/ExpressionExample.v) starts with just
globals and sweeps on return. In the body-error case the pending
exception still owns the whole traceback path. A later
[exception transfer](../theories/Iris/RegisteredTake.v) moves that
reference to the caller without changing the live roots.
`close_error` then reclaims the exception, traceback, frame, code and
filename together. The original globals reference remains. In the
code-alias case `close_alias` recovers the code and filename only after
the separate caller reference is returned. In the globals-alias case
the returned reference duplicates the caller's occurrence, and dropping
it leaves the same object live.
