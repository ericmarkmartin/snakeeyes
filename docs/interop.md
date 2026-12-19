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

## Executing a callback frame

[Frame lowering](../theories/Palladium/ExpressionFrame.v) checks the
arity and that the formal parameters are distinct. It binds the
evaluated arguments to the corresponding locals. A
[dispatch wrapper](../theories/Palladium/ExpressionDispatch.v) routes
failed checks to the fallback. The [frame binding](../theories/Palladium/ExpressionBody.v)
holds a root for the code object and for every literal during the call.
At this boundary a scalar result needs an explicit conversion to a
Python object. Internal functions can still return scalars.

[The identity frame](../theories/Palladium/ExpressionIdentity.v)
and native `Echo` agree on every unary call. On the caller side,
[`echo_references`](../theories/Palladium/ExpressionEcho.v) proves
that the input and returned value contribute at least two roots,
including when the input is also the callable.

For a more demanding example, [`verified_relay`](../theories/Palladium/ExpressionRelayHook.v)
uses the registry to run a no-argument frame equivalent to
`return obj.field`. Its constant table supplies the receiver and its
name table supplies the string. The primary lookup replaces a class
descriptor and raises. There are two verified configurations.

| Exception classification | What the outer caller observes |
| --- | --- |
| Missing attribute | The saved descriptor binds, then returns the very string used for the lookup |
| Other exception | The same exception identity becomes pending, without binding the descriptor |

In both cases the replacement survives and the displaced descriptor
is retired. The [nesting rule](../theories/Palladium/ExpressionNest.v)
keeps caller loans live, then releases the extra code, pool and argument
roots as the frame unwinds. [The trace proof](../theories/Palladium/ExpressionTraceOwnership.v)
requires progress on every reachable branch. It also transfers ownership
along any completed execution, so a successful trace cannot mask a
stuck alternative.

## The shared stack

[CallStack.v](../theories/Runtime/CallStack.v) gives frames and native
bodies a common operational calling convention. A body can take a
local step, request another call, or return a result. A request
saves the caller's continuation. Dispatch selects code in the current
world. On return, the stack supplies the result and pending exception
to that saved continuation. A successful reply always clears the
indicator.

[The Python participant](../theories/Palladium/FrameControl.v) splits
an `InvokeObject` instruction into a request and a resumption.
[`frame_independent`](../theories/Palladium/FrameSteps.v) shows
that changing the abstract call relation has no effect on its steps.
The [native participant](../theories/Runtime/NativeStack.v) implements
`Echo` and `Relay` with abstract machine instructions. A different
participant can choose its own internal code and return addresses.

For `return relay(read)`, the [example](../theories/Palladium/StackCallbacks.v)
passes through these states.

| Active code | Suspended callers | Action |
| --- | --- | --- |
| Python caller | None | Evaluate the two locals and request the native call |
| Native relay | Python caller | Request `read()` with no arguments |
| Python reader | Relay and Python caller | Evaluate `obj.field` and replace the class descriptor |
| Native relay | Python caller | Forward the returned name or pending error |
| Python caller | None | Return the value or propagate the error |

[`call_termination`](../theories/Palladium/StackRuns.v) proves that
the completed call relation and finite stack executions agree in both
directions. [The frame theorem](../theories/Palladium/FrameStackRuns.v)
recovers the expression semantics with those calls. The [native
theorems](../theories/Runtime/NativeStackRuns.v) derive the behavior of
`Echo` and `Relay` from their instructions. The machine never asks a
specification what a nested call will return.

A matching trace alone leaves open whether another execution gets
stuck. [The stack WP](../theories/Palladium/StackLink.v) checks every
successor. Dispatch takes a genuine step before a selected body can
assume the linked contract. [The graph proof](../theories/Palladium/StackProgram.v)
then connects arbitrary Python frames and both native entries, including
a fallback that raises on unsupported calls. The [concrete example](../theories/Palladium/StackCallbackSafety.v)
discharges the callback and ownership premises from a fresh graph.
In this version there is an extra root for the displaced descriptor.
Both exits release the temporary while preserving the original owner's
reference. The [recursive example](../theories/Palladium/RecursiveSafety.v)
uses the same linking rule with no fixed depth bound.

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

[The generated client WPs](../examples/c_functions/Stack.v) take this
further. Each completed Caesium call produces a matching execution of
the shared stack from the outer Python caller. The C postcondition
also returns the argument loan and describes the actual C result.
The success case owns another reference. The failure case returns
a null pointer and the exception is pending in the updated world.

[StackClients.v](../implementations/cpython/StackClients.v) uses
the extracted CPython `Py_IncRef` and `PyObject_CallNoArgs` bodies.
[CallViews.v](../theories/Runtime/CallViews.v) interprets an empty
positional vector and absent tuple and keyword dictionary with the
same call relation. Packed arguments and keyword calls remain the
responsibility of the supplied model. The echo proof requires physical
count access. The relay proof requires the [vectorcall implementation
resources](cpython-vectorcall.md), including its callback and fallback
obligations.

These results use the participant with abstract native instructions.
The [native test](../examples/c_functions/check_c_functions.py)
runs the generated clients in CPython and checks alias counts, nested
reentry, the original exception identity, mutation of the class, and
descriptor lifetime with and without a surviving owner.

## Stepping C on the shared stack

[NativeMachine.v](../theories/CAPI/NativeMachine.v) supplies another
participant for sequential Caesium. It pairs the abstract world with
Caesium's heap and function table. Each ordinary instruction takes
one Caesium primitive step. A call to an external import can finish
immediately or suspend with a request to dispatch an object. The
suspended frame saves the evaluation context, including any C callers.
When the callee returns, the context receives an object pointer or
null and continues in the callee's final state. The pending exception
distinguishes different errors with the same null representation.

[NativeFocus.v](../theories/CAPI/NativeFocus.v) proves the active
call site unique. The bridge only applies at addresses absent from
the C function table. [NativeActions.v](../theories/CAPI/NativeActions.v)
shows that a reducible instruction cannot also take an import step.
[NativeRuns.v](../theories/CAPI/NativeRuns.v) gives equivalences for
completed runs through instructions, imports, reentry and returns.
Caesium's stack allocation failure can keep stepping forever and
cannot justify any completed call.

The binding assumes injective, non-null object pointers. Its import
relation describes the supported calls and their effects. Ownership
and physical implementation obligations still need separate proofs.

### Generated callbacks inside a Palladium call

[CallbackInstructions.v](../examples/c_functions/CallbackInstructions.v)
uses the actual function maps emitted by RefinedC for `client_echo` and
`client_relay`. The proofs allocate their parameter slots, take both
phases of each pointer load and free the slots at the return statement.
`execute_relay` in
[CallbackExecution.v](../examples/c_functions/CallbackExecution.v)
characterizes the native entry for an arbitrary Python participant.
Its nested call may modify either part of the world. The suspended
frame has to be releasable in the resulting heap.

[FrameProduct.v](../theories/Palladium/FrameProduct.v) reuses lowered
Python code in a world with extra state. It preserves the exact
instruction count. The reader can run with a suspended C frame and a
log of reference increments because its operations preserve those
components. It needs no agreement on nested calls it never makes.

[MixedRefinement.v](../examples/c_functions/MixedRefinement.v) relates
completed executions in both directions for the two top-level programs.
Every concrete execution projects to an abstract execution, including
the final hook world and result or exception identity. Given room for
two pointer parameters, every such abstract outcome is realized by a
concrete execution that restores the C heap bytes and function table.
The allocation history still records the dead stack slots.

[MixedPrograms.v](../examples/c_functions/MixedPrograms.v) proves
existence from a specific initial state, with no unproved storage or
dispatch premises. Echo returns object 11 and records one increment.
The nested reader returns object 6 or raises exception 7 after the
class change. Its caller is the generated C relay, whose own caller
is a Palladium frame. Both imports remain abstract. The transferred
pointers name opaque Python objects outside the C stack heap.

### Safety of the mixed program

Start with [MixedSafety.v](../examples/c_functions/MixedSafety.v).
Each theorem pairs an execution witness with Iris adequacy for the
same machine and initial state.

| Theorem | Program | Outcome on return |
| --- | --- | --- |
| `echo_verified` | Call `client_echo` with object 11 | Return 11 with a separate root and record one increment |
| `reentry_verified` | Call `client_relay` with the reader | Return the attribute name object 6 after replacing the descriptor |
| `reentry_error_verified` | Call the same relay with the raising reader | Return through C with null and propagate the pending exception object 7 |

Adequacy rules out stuck states, even along a run that never returns.
Every completion restores the C heap bytes and function table, keeps
the heap invariant, and leaves a closed object graph with a live
callable, argument and result or exception. The theorem allows
the allocation failure loop described above.

[MixedWP.v](../examples/c_functions/MixedWP.v) proves the open method
contracts for any compatible Python participant. The retain import
creates a separate root while the original argument stays borrowed.
The relay invokes the linked call specification with the actual C
return context on the stack. It needs the callee to preserve enough
storage to free the two saved slots. [MixedLink.v](../examples/c_functions/MixedLink.v)
discharges that premise for this registry. Any zero-argument call
selects either the reader or the error path. Both preserve C memory,
even though the reader can change the Python graph.

This first example uses the abstract object graph for both imports.
The next examples install the reference counter and the public call
wrapper in the mixed stack. The [implementation proofs](#what-is-linked)
for the internal vector dispatcher have additional physical premises.

### Echo with a physical reference count

[EchoInstance.v](../implementations/cpython/EchoInstance.v) keeps the
Palladium caller, the extension and the dispatch rules above. It installs
the generated bodies of `Py_IncRef`, `Py_XINCREF` and `Py_INCREF` in the
C function table. Now `client_echo` reaches the count word in memory.
The import log stays empty. Only the argument has a physical header in
this example. The other objects use the runtime graph.

Each theorem in [EchoPath.v](../implementations/cpython/EchoPath.v)
combines safety for every execution with a terminating execution from
the same starting state.

| Theorem | Roots for the argument on entry | Low 32 bits before and after a return |
| --- | --- | --- |
| `echo_one` | One | 1 → 2 |
| `echo_alias` | Two | 2 → 3 |
| `echo_last_store` | One, with an immortal count | 4294967294 → 4294967295 |
| `echo_saturated_run` | One, with a saturated count | 4294967295 → 4294967295 |

The returned pointer names the same object in every case. The caller
keeps its input loan and receives a new root, including at saturation.
The other twelve header bytes stay unchanged. [MixedEchoSafety.v](../implementations/cpython/MixedEchoSafety.v)
counts repeated roots separately and relates the word to roots, incoming
graph edges and any supplied external references.

The proof connects three levels of execution.

1. [EchoBody.v](../examples/c_functions/EchoBody.v) invokes the increment
   specification once. [EchoAdequacy.v](../implementations/cpython/EchoAdequacy.v)
   supplies the CPython proofs. [NativeAdequacy.v](../theories/CAPI/NativeAdequacy.v)
   turns their Iris postcondition into a statement about the final C heap.
2. [NativeClosed.v](../theories/CAPI/NativeClosed.v) and
   [NativeClosedWP.v](../theories/CAPI/NativeClosedWP.v) lift a safe,
   self-contained Caesium computation into the shared stack. Progress
   excludes an unresolved import at every reachable instruction.
   The `wp_closed_in` rule works under an arbitrary C evaluation
   context. [NativeUnder.v](../theories/CAPI/NativeUnder.v) factors
   each completed run into the helper's C path and the rest of the
   caller. The caller can reenter Python after receiving the helper's
   value and final heap.
3. [CallerWP.v](../theories/Palladium/CallerWP.v) checks the forwarding
   caller. In [MixedEcho.v](../implementations/cpython/MixedEcho.v),
   `mixed_count_path` relates completed stack runs in both directions
   to the abstract call and an actual Caesium path with the same result.

The witnesses specify the final C state exactly. The function table is
unchanged. The heap contains just the updated header. All seven stack
allocations have dead records, including the two integer locals of
`Py_INCREF`. A subsequent call can reuse the addresses with fresh
allocation identities.

[EchoHistory.v](../implementations/cpython/EchoHistory.v) starts a
second call in that exact state, retaining the first result alongside
the input. The count goes from two to three. The second return leaves
fourteen dead records. The theorem pairs the two safety proofs at the
same intermediate heap and root multiplicity. Each entry bootstraps
its own Iris resources.

[NativeStackStorage.v](../theories/CAPI/NativeStackStorage.v) records
the allocations of suspended callers in return order.
[NativeStackAdequacy.v](../theories/CAPI/NativeStackAdequacy.v) frames
their ownership around a closed native WP. The proof uses Caesium's
free rules to establish that the actual return heap admits each
pending release and that the callee's observation will hold after
those releases. [EchoFrames.v](../implementations/cpython/EchoFrames.v)
uses this rule for the increment with any number of suspended callers.

#### Finding a finite Caesium execution

[NativeExecute.v](../theories/CAPI/NativeExecute.v) searches for a
path through a subset of Caesium. It takes the generated expression,
the starting state, a depth limit and a list of proposed stack locations.
Every successful result carries a proof built from the ordinary Caesium
steps. [NativeSegment.v](../theories/CAPI/NativeSegment.v) composes the
steps under their actual evaluation contexts.

* [NativeFrameCheck.v](../theories/CAPI/NativeFrameCheck.v) evaluates
  arguments in order, substitutes locals, enters the function table
  body and releases slots on return.
* [NativeWitness.v](../theories/CAPI/NativeWitness.v) checks provenance,
  alignment, allocation history, byte ranges and locks.
  [NativeMemory.v](../theories/CAPI/NativeMemory.v) follows both phases
  of non-atomic reads and writes.
* [NativeOperators.v](../theories/CAPI/NativeOperators.v) justifies
  arithmetic, casts, pointer offsets and null tests using the original
  operator rules.

For the operations it supports the checker also proves `stable_segment`.
An execution found in one function table can run in a larger table
that preserves every old entry. Calls use successful lookups, which
remain valid under extension. The proof covers the individual primitive
steps accepted by the checker. A Caesium operation that observes an
absent entry would need a separate argument.

The checker rejects a six-slot plan for Echo and reuse of the dead
allocation identities. Rejection makes no claim about other paths.
The safety proofs still allow the stack allocation failure loop.
Executable linking, the rest of the interpreter heap and concrete
dispatch back into Python remain separate obligations.

## Repeated crossings of the language boundary

Suppose a Python program uses the two abstract extensions and we want
to install the generated methods. Calls can now leave several C frames
suspended. Requiring an inner call to return exactly the same Caesium
state would exclude a successful inner `echo`. It frees its argument
slots, but Caesium retains records of past allocations.

[NativeHistory.v](../theories/CAPI/NativeHistory.v) specifies what must
survive a call. The function table and heap bytes are unchanged, each
old allocation record is still present, and a valid heap remains valid.
[NativeResume.v](../theories/CAPI/NativeResume.v) uses these facts to
release a suspended caller's parameters. The Python world is separate
and may change on either exit.

The proofs work for arbitrary Python frame registries that dispatch
these native methods only at unary calls. The retained-reference
operation may update the binding's private state while preserving the
abstract world.

| Result | What it guarantees |
| --- | --- |
| [`projected_termination`](../examples/c_functions/CallbackProjection.v) | Every completed generated execution gives an abstract execution with the same object or exception and final Python world. |
| [`realized_termination`](../examples/c_functions/CallbackRealization.v) | For each abstract execution there is a finite amount of free native space sufficient to construct a matching generated execution. |
| [`generated_calls`](../examples/c_functions/CallbackGraph.v) | Given the frame proofs, Iris establishes the recursive call contract with graph roots and the static method table. |
| [`generated_refinement`](../examples/c_functions/CallbackSafety.v) | For checked call expressions, a client can supply an abstract postcondition proof and an abstract completion. All generated runs are safe, all completions satisfy that postcondition, and sufficient space gives a completion. |

The last two statements use the fallback that raises a designated live
exception for an unknown callable or unsupported arity. The checker
handles locals, constants, name literals and nested calls. Effectful
operations such as field reads need additional frame evidence.

[NativeMachine.v](../theories/CAPI/NativeMachine.v) also lets a
runtime handle a missing call in the current C state. The
`native_with_fallback` rule passes both the world and that state
to the runtime. The original `caesium_participant` uses `keep_c`,
which requires an identical C state on either exit.

A handler that must run code first uses `native_with_resolver`. It
selects an answer and optionally a closed Caesium expression. The
machine steps that expression on the current heap. It publishes the
answer only after the C code returns. [NativeCompletion.v](../theories/CAPI/NativeCompletion.v)
characterizes completed calls by the actual instruction path and
final heap. [NativeCompletionWP.v](../theories/CAPI/NativeCompletionWP.v)
lifts a safety proof for the expression into the suspended stack.
This mode is suitable for helpers that can finish without importing
services or reentering Python. Reentrant calls still use the ordinary
`Running` and `Request` rules.

[DispatchBinding.v](../implementations/cpython/DispatchBinding.v)
specifies what a handler must establish in the nested example. It
can write the thread's exception slot, provided the result agrees
with the logical exception, the code and reserved space survive,
and every suspended caller can still return with the expected bytes
at the borrowed object's address.

[NativeCapacity.v](../theories/CAPI/NativeCapacity.v) reserves 16
aligned bytes per simultaneously active method on the target ABI.
Sequential calls can reuse the same bytes with fresh allocation
identities. A suspended relay adds one frame to its callee's bound.
The space premise is only for constructing a witness. Even with enough
space, the machine can take the allocation failure loop.

### A Python callback that enters C again

[NestedCalls.v](../theories/Palladium/NestedCalls.v) proves the
abstract result first. For a depth of two, a successful run has this
call sequence.

```text
Python caller
  C relay(thunk_2)
    Python thunk_2
      C relay(thunk_1)
        Python thunk_1
          C relay(thunk_0)
            Python thunk_0
              C echo(value)
```

Each [thunk](../theories/Palladium/FrameThunk.v) loads two rooted
constants and calls the first with the second as its argument.
[NestedGraph.v](../theories/Palladium/NestedGraph.v) constructs a finite
closed heap with separate callable and code identities for each thunk.
The failing variant replaces the last echo with a relay to an
unsupported object. That exception passes unchanged through every
saved C and Python continuation.

[`nested_safe` and `nested_returns`](../examples/c_functions/NestedSafety.v)
cover every finite depth `d`. The first proves safety and the precise
result. The second uses [the binding's trace](../examples/c_functions/NestedExecution.v)
to exhibit a run given space for `d + 2` methods. Echo records exactly
one increment on the original object. The failing variant records none.
`nested_verified` checks both variants at depth two from the concrete
empty heap, including the allocation bound and method table.
[Native tests](../examples/c_functions/check_c_functions.py) exercise
depths 0, 2 and 20 against CPython and check result identity, reference
counts and traceback depth.

### Nested calls with a physical reference count

What happens to the argument of `echo` while the relays return?
[CountedNesting.v](../implementations/cpython/CountedNesting.v) runs the
successful chain with CPython's increment functions installed. In the
first configuration, each
generated relay suspends two live C parameters when it calls
`PyObject_CallNoArgs`. That import passes control to the next Python
frame. The final thunk calls the generated `client_echo` on object 11.

[CountedCall.v](../implementations/cpython/CountedCall.v) relates the
root returned by Echo to the increment in the header.
[NestedRoots.v](../implementations/cpython/NestedRoots.v) accounts for
the original root in the thunk's constant table. The new root passes
through every caller. [RelayWP.v](../examples/c_functions/RelayWP.v)
lets each relay release its own two slots on return.
[`counted_nested_safe`](../implementations/cpython/NestedCountSafety.v)
then gives a fact about the heap visible to the outermost Python caller.
At every finite depth, all executions are safe and each return delivers
the original identity with the updated count, no pending exception and
no change to the abstract retain log. Stack allocation can still loop.

[NestedWitness.v](../implementations/cpython/NestedWitness.v) constructs
finite executions by checking proposed stack locations at each call and
each return. [NestedInstance.v](../implementations/cpython/NestedInstance.v)
starts with a count of one and checks the entire final heap. The count
is two, the remaining header bytes are unchanged, and the only other
changes are records of freed stack allocations.

| Relays | Freed relay slots | Freed Echo and increment slots |
| ---: | ---: | ---: |
| 1 | 2 | 7 |
| 4 | 8 | 7 |
| 21 | 42 | 7 |

Two negative cases reuse a live relay slot or give Echo a fresh allocation
identity at a live relay address. The checker rejects both plans.

### Installing `PyObject_CallNoArgs`

[WrappedInstance.v](../implementations/cpython/WrappedInstance.v) adds
CPython's public call wrapper at address 112. The relay now enters a
second C function before requesting a Python call. Two services remain
abstract. `_PyThreadState_GET` returns a fixed thread-state pointer, and
`_PyObject_VectorcallTstate` requests the nullary call on the shared stack.

[NoArgsSteps.v](../implementations/cpython/NoArgsSteps.v) follows the
generated body. It writes the thread pointer into a previously uninitialized
local, reads it and the callable back, and casts the argument count to
`size_t`. The dispatcher accepts exactly the vector
`(thread, callable, NULL, 0, NULL)`. The two C frames stay live while
the callable runs. They resume with the same C pointer and pending
exception, first returning from the wrapper, then from the relay.

* [NativeLocals.v](../theories/CAPI/NativeLocals.v) tracks allocation
  of locals before arguments and their release in the opposite group order.
  [NativeInitialize.v](../theories/CAPI/NativeInitialize.v) proves the
  write preserves provenance and the neighboring argument.
* [NoArgsRelay.v](../implementations/cpython/NoArgsRelay.v) builds a
  finite execution from a call and two valid frame releases.
  [NoArgsRelayWP.v](../implementations/cpython/NoArgsRelayWP.v) proves
  safety for all slot choices, including allocation failure.
* [NestedRelay.v](../implementations/cpython/NestedRelay.v) lifts a
  proof of the last call through any finite chain in either configuration.
  The success theorem `every_wrapper_safe` checks the same result and
  count as the public-import example.

At depth 20, the successful witness releases 21 pairs of C frames and
seven more slots in Echo and the increment functions. The failing witness
uses one more relay to call an unsupported object. It returns exception
7, releases all 88 slots and leaves the complete header unchanged.
The checker also rejects reuse of the outer relay's slots and overlap
between the wrapper's local and its callable argument.

#### Reusing the Python client's proof

[NestedClient.v](../theories/Palladium/NestedClient.v) checks the caller
and each thunk against the runtime-independent stack. Its postcondition
fixes the returned object or exception and the indicator. The input
references and result remain live in a closed graph.

The [transfer theorem](../implementations/cpython/NestedAgreement.v)
accepts any such postcondition proof for this family of programs.
It erases the C state and private log, keeps the indicator, and adds
the physical postcondition. Both configurations support every finite
depth on both exits. On the [error path](../implementations/cpython/ErrorNesting.v)
the outer caller holds object 11 and the fallback transfers a reserved
root for exception 7. [NestedErrorSafety.v](../implementations/cpython/NestedErrorSafety.v)
proves the original count still matches the graph and all input bytes
survive the frame releases.

[WrappedRefinement.v](../implementations/cpython/WrappedRefinement.v)
gives two ways of using the installed wrapper.

* `linked_client` transfers the client's safety and postcondition to all
  executions, including those that take the stack allocation failure loop.
* `deep_agreement` uses the two terminating witnesses at depth 20.
  Each abstract answer has a physical execution reaching the specified
  heap and each such execution gives an abstract answer. The
  `projection` lemma also covers executions with other stack addresses.

#### Which abstract answers have a finite C execution?

[StackAgreement.v](../implementations/cpython/StackAgreement.v)
proves both directions for every depth satisfying a stack bound.
`installed_agreement` uses the extracted wrapper. `imported_agreement`
uses the public import. The two programs agree on returned object and
exception identities, and preserve the input log. Both theorems hide
the choice of stack slots. They complement `projection`, which gives
the physical postcondition on every completion without a space premise.

At depth `d`, success uses `d + 1` relays. Failure uses `d + 2`. A
sufficient free interval starts at address 8192 in this example and
needs 16 bytes per relay for the public import, or 32 bytes with the
wrapper installed. The upper endpoint must fit the Caesium address
range. This is an existence result. The operational semantics still
permits divergence on allocation failure.

1. [NativeSegment.v](../theories/CAPI/NativeSegment.v) checks the
   Echo execution once for each function table. The caller may add
   disjoint memory. [NativeReplayBlocks.v](../theories/CAPI/NativeReplayBlocks.v)
   uses the final allocation records to check separation throughout
   the execution, including the stack slots already released.
2. [NativeReserve.v](../theories/CAPI/NativeReserve.v) chooses fresh
   locations above those records. It keeps the reserved identities
   available for the pending Echo call. The wrapper starts with a
   poisoned local and writes its thread pointer before dispatch.
3. [NestedRealization.v](../implementations/cpython/NestedRealization.v)
   builds a call at each depth. It uses the Iris proof at the leaf
   to release all pending frames in the resulting heap. The caller's
   header contains the incremented count after Echo or its original
   bytes after a missing call.

#### Replacing Python callback bodies with C

[FramedAgreement.v](../implementations/cpython/FramedAgreement.v)
starts with the [same nested caller](../theories/Palladium/NestedFrames.v)
and a per-call choice of implementations. The `from_python` corollary
uses checked Python bodies for both `echo(x)` and `relay(x)` throughout
the source program. On the target side both entries use the generated
C functions with the CPython wrapper and increment chain installed.

`replace_callbacks` transports any verified source postcondition for
this caller. The target proof adds the physical observation. The
`replacement_exits` theorem gives the same returned object or exception
in both directions under the stack bound. These statements concern
the outer caller's observations. The intermediate frames, step counts
and allocation histories differ between the two implementations.

### Suspending inside the vectorcall dispatcher

[DispatchWP.v](../implementations/cpython/DispatchWP.v) gives an open
stack rule for the generated `_PyObject_VectorcallTstate` function
on a nullary call. The Python participant, object pointers, entry
resolver and surrounding C evaluation context are parameters. The
rule requires neither a fixed result nor the original world on return.
[DispatchLink.v](../implementations/cpython/DispatchLink.v) plugs a
completed nested call into that same context.

| Function pointer from lookup | Where the stack suspends | Work after reentry |
| --- | --- | --- |
| A function address | The selected vectorcall function | Store the reply, reload thread and callable, check result, return |
| Null | `_PyObject_MakeTpCall` with the masked count | Return directly |

[DispatchLabels.v](../implementations/cpython/DispatchLabels.v) looks
up the four blocks in the generated function after substitution of its
eight slots. [DispatchSteps.v](../implementations/cpython/DispatchSteps.v)
executes the loads, stores, null comparison and branches.
[DispatchResume.v](../implementations/cpython/DispatchResume.v)
starts in the heap the callback leaves behind. On a direct call the
reply may be null with an exception pending. The checker sees both
pieces of information and the new world.

[NativeActivation.v](../theories/CAPI/NativeActivation.v) keeps the
caller’s resources separate while a closed C computation runs.
[NativeReply.v](../theories/CAPI/NativeReply.v) proves the result local
can receive the actual pointer and that the argument bytes remain
readable after this write. [DispatchReserve.v](../implementations/cpython/DispatchReserve.v)
uses the stronger rule only on the direct path.

The first configuration uses [import contracts](../implementations/cpython/VectorServices.v)
for the current slot, the checker on consistent replies and the
mask operation on zero.
The two external call sites request an object call on the shared
stack. The [separate component proofs](cpython-vectorcall.md)
cover the field reads and checks with their physical resources.

#### Reading the slot on the mixed stack

Consider a Python caller that evaluates `return relay(reader)`.
The generated C method `client_relay` calls `PyObject_CallNoArgs`.
The reader is a Palladium frame for `return obj.field`. It changes
a class attribute, then returns the original name object or raises
the original exception. The caller has to account for the change
even when the lookup fails.

[ProbeProgram.v](../implementations/cpython/ProbeProgram.v)
uses one stack for the caller, the relay, CPython's public wrapper,
its dispatcher and the reader. The generated
`_PyVectorcall_FunctionInline` determines the route in that execution.
The [three memory images](../implementations/cpython/VectorProbeInstance.v)
exercise different reads.

| Class flags and instance | What the lookup reads | How it invokes the reader |
| --- | --- | --- |
| Vectorcall disabled | Class pointer and flags only | Fallback |
| Vectorcall enabled, null slot | Also the offset and eight bytes of the instance | Fallback |
| Vectorcall enabled, populated slot | The same fields with a function pointer at offset 48 | Direct |

The first instance ends immediately after its class pointer and
its class has poison in the offset field. The enabled instances use
the [byte-copy model](cpython-vectorcall.md#a-library-model-for-the-copy)
to copy the slot. [VectorProbe.v](../implementations/cpython/VectorProbe.v)
lends the relevant bytes from the original heap, including their
pointer provenance. It proves lookup is safe under arbitrary legal
stack allocations. The [dispatcher rule](../implementations/cpython/DispatchLink.v)
requires this evidence only for the current receiver.

[ProbeReplay.v](../implementations/cpython/ProbeReplay.v) reuses
the finite lookup path under twelve words of suspended C frames.
The [lookup certificates](../implementations/cpython/VectorProbeWitness.v)
use just four entries for the probe, `Py_TYPE`, `PyType_HasFeature` and
the copy. The same certificates work after installing the surrounding
relay, dispatcher and helpers.
The lookup retires eight temporary allocations on the disabled path
and twelve when it copies a slot. The fallback then runs the generated
count mask. All three routes preserve the new allocation records
when the dispatcher resumes.

[ReturnAttributeWP.v](../theories/Palladium/ReturnAttributeWP.v)
checks that the reader lowers to two loads and an attribute lookup.
[ProbeOwnership.v](../implementations/cpython/ProbeOwnership.v) releases
the temporary operands and retains a separate root for the result.
In particular the returned identity 6 aliases the name in the code
table. On error the pending exception holds identity 7. Both paths
keep the caller's original loans and the displaced descriptor live.

[ProbeAgreement.v](../implementations/cpython/ProbeAgreement.v)
proves safety and a completed execution for every combination of
route and outcome. [ProbeRefinement.v](../implementations/cpython/ProbeRefinement.v)
transfers a client postcondition from the abstract stack. It also
proves equality of reachable results and final hook worlds with
the original relay that imports `PyObject_CallNoArgs`.

[ProbeInstallation.v](../implementations/cpython/ProbeInstallation.v)
states what another installation must supply. It preserves the class
and instance, links the functions needed by the dispatcher and provides
the storage the checker will read for this result. Safety and client
postcondition transfer use only these facts. The proof of a completed
execution also reserves space. The count mask returns before the reply
checker starts, so both can use the same temporary addresses with fresh
allocation identities.

The original table imports the thread pointer and result checker.
[ProbeTable.v](../implementations/cpython/ProbeTable.v) installs
`_PyThreadState_GET` and `_Py_CheckFunctionResult` for both outcomes.
The [storage proof](../implementations/cpython/ProbeStorage.v)
provides a TLS cell and an addressable name object with an unreadable
header. The checker can compare that pointer without inspecting string
bytes. On success the table can also install `_PyErr_Occurred` with
an initially clear thread field. On failure the table imports that
read from the stack's pending exception. The lemma
`reader_error_needs_store` proves that preserving a clear field would
make the physical check invalid after a raise.

[ProbeChecked.v](../implementations/cpython/ProbeChecked.v) proves that
changing these bindings preserves the reachable result and final hook
world in all three layouts. The direct function and fallback still
request the Python frame through services. The deeper examples below
allow the route to depend on the current world.

#### Publishing a Python exception to C

Consider the same reader with the thread field initially clear. The
[installation](../implementations/cpython/DeliveryTable.v) now includes
the public and internal exception setters, the TLS getter and the
physical exception reader for **both** outcomes. Changing the behavior
of the Python hook leaves this table and initial heap alone.

| Python operation | Work before resuming C | Caller observes |
| --- | --- | --- |
| Return the name | No setter call | A new root for identity 6 and a clear indicator |
| Raise during lookup | Run `PyErr_SetRaisedException` on identity 7 | The original exception as the pending root, with the C field pointing to it |

The [delivery adapter](../theories/Runtime/ExceptionDelivery.v)
intercepts a Python instruction that goes from a clear state to a
pending exception. It saves the instruction's successor and exception
identity, then runs the binding's delivery steps. Until they finish,
the hook's mutation has happened and the caller is still suspended.
Neither forwarding an existing exception nor resuming a frame with
one starts a second delivery. [The Palladium proof](../theories/Palladium/DeliveredAttributeWP.v)
uses this protocol without mentioning a C pointer or a CPython layout.

The [Caesium binding](../theories/CAPI/NativeDelivery.v) executes a
closed C call for delivery. The [setter proof](../implementations/cpython/DeliverySafety.v)
loans the thread field to the call and [reassembles the heap](../theories/CAPI/NativePatch.v)
with just that field changed. This case starts with a null old
exception, so the generated `Py_XDECREF` has no destructor to run.
On the direct route `_Py_CheckFunctionResult` then reads the field
through `_PyErr_Occurred`. On failure that read follows the pointer
to the exception's class. The exception itself remains the pending
identity. On the fallback route the dispatcher returns the service's
reply directly.

The [safety theorem](../implementations/cpython/DeliveryObservation.v)
tracks the Python roots, the hook mutation, the vectorcall layout and
the physical field across all legal stack allocations. The separate
[execution proof](../implementations/cpython/DeliveryExecution.v)
reserves the lookup and [setter traces](../implementations/cpython/DeliveryWitness.v)
before allocating the outer frames. The count helper leaves all six
setter identities unused. After delivery, space remains for the checker.
[DeliveryAgreement.v](../implementations/cpython/DeliveryAgreement.v)
transfers an abstract client postcondition and proves equality of
reachable Python results and final hook worlds. There is no restriction
on the final native heap in the definition of a reachable outcome.

This example still supplies services for the direct call target and
`_PyObject_MakeTpCall`. The hook operation uses the abstract lookup
model. The proof concerns the installed frames, exception storage and
call protocol. It assumes neither a CPython bytecode evaluator nor a
physical implementation of the Python object graph.

#### Hiding delivery steps

A client can reason about the completed publication as part of the
operation that raised. [DeliveryLocal.v](../theories/Runtime/DeliveryLocal.v)
defines this shorter step by requiring an actual path from the
producer's updated world to the state after delivery. The binding may
choose among several paths and change its state along the way.

[Entry replacement](../theories/Runtime/LocalEquivalence.v) gives two
participants the same assumption about nested requests. Equivalence
under that assumption lifts to mutually recursive calls by induction
on completed executions. The [stack theorem](../theories/Runtime/DeliveryMixed.v)
also handles suspended callers with their original return addresses.
Completed runs agree on the result and entire final world, including
the binding's state. They can take different numbers of steps.

Safety needs separate arguments in the two directions.

* [Expanding a step](../theories/Palladium/PublicationSafety.v)
  requires progress throughout delivery for each possible fresh
  raise. Otherwise an unsafe binding path could disappear from the
  set of completed runs.
* [Collapsing a step](../theories/Palladium/PublicationReverse.v)
  uses one completing path for each such raise to establish progress.
  If the only available operation starts a task that runs forever,
  hiding that task could leave the shorter program stuck.

Each rule can restrict these obligations to a caller's invariant.
The [combined theorem](../theories/Palladium/PublicationEquivalence.v)
preserves Iris adequacy for any postcondition when both facts hold for
all fresh raises. It allows other paths to diverge.

#### Choosing a route at each nested call

[DispatchInstance.v](../implementations/cpython/DispatchInstance.v)
installs the vector dispatcher in the same function table as the
public wrapper, generated methods and increment chain. `routed_safe`
allows slot availability to depend on the world and the callable.
A single execution can use both paths.

[DispatchChain.v](../implementations/cpython/DispatchChain.v) composes
one return rule per suspended C function. [DispatchSafety.v](../implementations/cpython/DispatchSafety.v)
uses those rules after the final callback. Success returns the same
object with one additional root and an incremented count. A missing
call propagates the same exception through every dispatcher and
preserves the original object bytes. Both statements hold at every
finite nesting depth, including when the allocator can diverge.

[DispatchAgreement.v](../implementations/cpython/DispatchAgreement.v)
connects this installation to the Python caller. `routed_replacement`
transfers an arbitrary proved postcondition for the source program,
with any choice of abstract native entries or Python callbacks.
`python_to_vector` starts with Python bodies throughout.
`routed_projection` maps each completed target run back to the source
and retains the physical observations. None of these three results
depends on a stack bound.

For the other direction, `routed_exits` proves the same exits are
reachable on both sides when enough address space is available.
[NativeWords.v](../theories/CAPI/NativeWords.v) reserves aligned words
above a checked future execution and allows local writes in the new
interval. [DispatchSpace.v](../implementations/cpython/DispatchSpace.v)
uses this rule to allocate the three locals and five arguments.
Each relay, public wrapper and dispatcher together occupy 12 words
or 96 bytes on this ABI. For a caller of depth `d`, the sufficient
bound is

| Exit | End of the required region |
| --- | --- |
| Return object 11 | `8192 + 96 * (d + 1)` |
| Raise exception 7 | `8192 + 96 * (d + 2)` |

The Echo computation, including the header update, fits below 8192.
[DispatchRelayRun.v](../implementations/cpython/DispatchRelayRun.v)
resumes all three functions in the heap left by the callback.
[DispatchRealization.v](../implementations/cpython/DispatchRealization.v)
builds the finite execution using the [same induction](../implementations/cpython/NestedRuns.v)
as the other bindings. The `alternating_exits` example takes depth
1000 and selects a route by the parity of the callable identity.
These bounds guarantee a finite witness. Caesium also permits
allocation failure, so they do not imply termination of every run.

#### Installing the vector count helper

`vector_table true` installs the generated [count helper](cpython-vectorcall.md#a-count-helper-with-a-live-caller)
at address 208. The direct branch never visits that address. On the
fallback branch, [MaskService.v](../implementations/cpython/MaskService.v)
reserves a temporary word and [MaskCall.v](../implementations/cpython/MaskCall.v)
plugs the execution into the assignment to the dispatcher's count local.
Python receives control only after the helper has returned.

[MaskWP.v](../implementations/cpython/MaskWP.v) uses the helper's
safety proof under the caller's evaluation context. The next invocation
sees the actual heap after the helper returns. A single extra 16-byte
pair added to the bounds above covers the helper at every depth. Its
argument uses eight bytes and no two such arguments are live at once.

[DispatchAgreement.v](../implementations/cpython/DispatchAgreement.v)
proves `install_mask` for every route policy. Under this bound the two
tables have exactly the same reachable returns and exceptions, even
when the chain alternates between direct and fallback dispatch.
`python_to_table` also transports the graph proof for the Python caller
to either configuration, independently of the bound.

#### Installing the result checker

`linked_table true mask` installs CPython's generated
`_Py_CheckFunctionResult` at address 240.
[ReplyLabels.v](../implementations/cpython/ReplyLabels.v) resolves the
branches in that body. [ReplySteps.v](../implementations/cpython/ReplySteps.v)
executes both pointer tests, the read of the thread argument and
the return in the original C context.

| Callback result | Pending exception | Value read from `_PyErr_Occurred` | Result after checking |
| --- | --- | --- | --- |
| Object 11 | None | `NULL` | Same object 11 |
| `NULL` | Exception 7 | Class 0 | `NULL` with exception 7 still pending |

The import at address 272 reads the indicator from the mixed stack.
`nested_indicator` proves that the class pointer agrees with the
[registry](../theories/Palladium/NestedGraph.v).
[DispatchHeap.v](../implementations/cpython/DispatchHeap.v) allocates
a live header for that class. [NativeValidity.v](../theories/CAPI/NativeValidity.v)
derives the returned object's pointer validity from its observed count
bytes and the actual heap invariant. These facts justify the comparisons
against `NULL` in Caesium.

[ReplyService.v](../implementations/cpython/ReplyService.v) allows
arbitrary legal argument slots. [NativeReclaim.v](../theories/CAPI/NativeReclaim.v)
proves that releasing a read-only argument frame restores its caller's
bytes. Retired allocation identifiers stay in the history.
[NativeAvailability.v](../theories/CAPI/NativeAvailability.v) accounts
for the result write, helper call and releases as the stack unwinds.
[ReplyCall.v](../implementations/cpython/ReplyCall.v) uses these facts
for safety and for a finite witness.

The checker needs four pointer slots. Its call comes after reentry.
The count helper runs before reentry. The extra 32 bytes in
`fits_linked true mask` cover **both** helpers at any depth.
[DispatchAgreement.v](../implementations/cpython/DispatchAgreement.v)
proves `install_checker` and `linked_exits` under this bound.
`linked_replacement` and `python_to_linked` transfer safety and the
source postcondition without a capacity assumption.
`alternating_helpers` instantiates all four combinations of the two
helpers at depth 1000.

This mixed example admits the two consistent result and indicator
pairs above. The [component proof](../implementations/cpython/CheckCall.v)
handles physical thread state separately. A native extension that
violates its return convention would need the diagnostic branches
and a different contract at the callback boundary.

#### Reading the current thread from TLS

[ThreadInstance.v](../implementations/cpython/ThreadInstance.v)
installs the generated `_PyThreadState_GET` alongside both vector
helpers. The translated TLS cell is at 832 and contains the address
of the current thread. [NativeLend.v](../theories/CAPI/NativeLend.v)
and [ThreadSupply.v](../implementations/cpython/ThreadSupply.v)
prove that the cell and its read lock count survive entry to the
relay and wrapper. Each wrapper reads the pointer before calling
the dispatcher. This is a sequential model of the TLS slot.

Even a function with no arguments or locals can enter Caesium’s
`AllocFailed` loop. [NativeSteps.v](../theories/CAPI/NativeSteps.v)
handles that branch in the safety proof. [NativeRuns.v](../theories/CAPI/NativeRuns.v)
rules out a finite exit from the loop under any caller context.
The successful call uses no extra argument or local slots.

[DispatchProfile.v](../implementations/cpython/DispatchProfile.v)
shares the nested execution and proof transfer across installations.
Each configuration supplies the installed functions and initial
storage, a checked run of Echo, and space for suspended frames.
[ThreadAgreement.v](../implementations/cpython/ThreadAgreement.v)
proves `install_thread` under the same bound as the result checker,
transfers the Python caller’s postcondition in `python_to_thread`,
and checks both outcomes through 1000 alternating calls.

#### Carrying the exception through suspended returns

The stronger `profile_observed` theorem also records the final
function table and the evidence needed to check the reply again.
[PendingFields.v](../implementations/cpython/PendingFields.v)
distinguishes a logical indicator service from an installed reader.
For an installed reader, the thread field must contain either
`NULL` or the address of the pending exception. In the latter
case the exception's type field must also contain the expected
class address.

[NativeFields.v](../theories/CAPI/NativeFields.v) uses the allocation
kind and byte provenance to keep these cells separate from stack
slots. The proof covers storing a result and releasing any number
of frames. [NativeFieldUpdate.v](../theories/CAPI/NativeFieldUpdate.v)
allows a runtime service to replace one field under an active stack
while preserving a borrowed object's bytes through all resumptions.
[NativeActivation.v](../theories/CAPI/NativeActivation.v) also lets the
Echo proof frame the thread storage across a real count increment.
These facts apply to all admissible stack allocations.

#### Reading the pending exception in C

[IndicatorInstance.v](../implementations/cpython/IndicatorInstance.v)
installs the generated `_PyErr_Occurred` and `Py_TYPE` as ordinary
Caesium functions. The first reads the instance pointer at thread
offset 112. Only a non-null pointer makes it follow the type pointer
at object offset 8. The result checker therefore sees a class, while
the program propagates the original exception instance.

[IndicatorAgreement.v](../implementations/cpython/IndicatorAgreement.v)
transfers a Python caller's safety proof and postcondition to this
installation. Safety covers every legal choice of stack storage,
including the nonreturning `AllocFailed` path.
[IndicatorWitness.v](../implementations/cpython/IndicatorWitness.v)
also proves that a completing execution exists when the stack fits.
At most six helper slots coexist, four in the checker and one in each
reader. The witness reserves 48 bytes for those slots and 96 per
suspended relay, starting at address 8192. Success uses `depth + 1`
relays and failure uses `depth + 2`.

`indicator_readback` checks the **final heap** after all the relays
have returned. On success the field contains `NULL`. On failure it
contains the address of exception 7, whose header points to class 0.
The depth-1000 examples cover direct and alternating dispatch.
[ThreadRejection.v](../implementations/cpython/ThreadRejection.v)
still models the initial transfer of an already owned exception
into the thread as a runtime operation. Selecting the vectorcall
slot and implementing the requested object call also remain separate
from the two C reads.

#### Installing the exception in C

[RaiseInstance.v](../implementations/cpython/RaiseInstance.v)
adds the generated `_PyErr_SetRaisedException` and `Py_XDECREF` to
the same function table. A runtime service selects a preowned
exception, object 7. It requests the setter with the current thread
and the exception pointer, leaving the heap untouched at this point.
The setter reads the old value, stores the new pointer and calls
`Py_XDECREF` on the saved value. The old value is `NULL`, so the
decrement returns without calling `Py_DECREF`. This path needs no
assumptions about a destructor.

[RaiseCompletion.v](../implementations/cpython/RaiseCompletion.v)
uses the same [store proof](../implementations/cpython/Raised.v)
as the exception API. Its two observations distinguish the C helper
returning `void` from the outer call returning `NULL`. The thread
now points to exception 7. The original count and type bytes of
argument 11 must still be readable after all the callers resume.
`raise_entry` in [RaiseAgreement.v](../implementations/cpython/RaiseAgreement.v)
proves that every completed response on this fallback requires an
execution of the setter, including its changes to the shared heap.

`raising_transfer` preserves the Python client's postcondition.
`raising_readback` recovers the final instance and class pointers on
failure and the clear field on success. `install_setter` proves that
the set of reachable results is unchanged when the stack fits.
The [finite path](../implementations/cpython/RaisePath.v) needs
four pointer slots. Those allocation identities and addresses
are already reserved for Echo on the mutually exclusive success
path. [NativeReplay.v](../theories/CAPI/NativeReplay.v) lets the
two paths share that reservation. `raise_alternating` checks the
same depth-1000 bound for success and failure.

This installation covers the store into a clear indicator. Constructing
the exception, choosing it for this error and replacing an already
pending exception with a possible last-reference callback remain
separate obligations.

#### Calling the public setter

The public `PyErr_SetRaisedException(exc)` accepts a single exception
pointer. [PublicRaise.v](../implementations/cpython/PublicRaise.v)
gets the thread by running the generated `_PyThreadState_GET`.
[NativeFrozen.v](../theories/CAPI/NativeFrozen.v) lends the getter the
eight TLS bytes from the suspended heap. The caller recovers the exact
bytes, the rest of the heap and its allocation records. It can then
use the internal setter proof above. The generated public wrapper
receives no thread argument from the service.

[PublicRaisePath.v](../implementations/cpython/PublicRaisePath.v)
checks the call with all six pointer slots live at the deepest
point. The public argument and local occupy two and the internal
setter and `Py_XDECREF` occupy four. Echo uses only four bytes in
its sixth slot. [DispatchProfile.v](../implementations/cpython/DispatchProfile.v)
therefore records each branch's allocation history separately.
Both branches fit below the original reservation at address 8192.

In [PublicRaiseAgreement.v](../implementations/cpython/PublicRaiseAgreement.v),
`public_transfer` preserves the Python postcondition and the physical
indicator. `public_readback` identifies the exception and its class
after the last suspended caller returns. `install_public_setter`
proves both installations have the same reachable results when
the stack fits. The depth-1000 example alternates the two dispatch
routes. This is still a single-threaded execution starting with
a clear indicator and an already owned exception.
