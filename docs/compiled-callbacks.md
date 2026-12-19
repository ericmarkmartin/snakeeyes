# Palladium calls into generated C

A field lookup can remove a descriptor from its class, pass that
descriptor to C, and still return it to the Python caller. What if
the caller immediately uses the result as a second field name?
The second lookup can raise while the first result stays live.

Start with [`compiled_query_verified`](../examples/c_functions/HookSequence.v).
The proof uses one operational machine for both calls, including the
generated body of [`client_echo`](../examples/c_functions/c_functions.c).
Its abstract contract says that the caller recovers its argument and
receives a new owned reference to that same identity. The implementation
calls `Py_IncRef` before returning the pointer.

## Two lookups, one native history

The first operation calls a dynamic attribute reader on receiver 2.
On success the client keeps the object and passes it back as the
second name. A first-call exception skips the second call.
[HookFollow.v](../theories/Palladium/HookFollow.v) gives the exact
public result. In the table, numbers are object identities in the
[example heap](../theories/Palladium/HookStackGraph.v).
The increment import logs the retained identity, most recent first.

| First input and path | Saved result | Last outcome | Added to the log |
| --- | --- | --- | --- |
| Field 6, getter succeeds | Descriptor 14 | Raised 31 | 14 |
| Field 6, getter raises and the fallback handles it | Name 6 | Returned 13 | 6 |
| Field 6, getter raises and the exception passes through | None | Raised 7 | Nothing |
| Absent name 12 | Name 12 | Raised 15 | 12 |
| Receiver 2 as an invalid name | None | Raised 31 | Nothing |

In the first row, the getter removes its own class entry before Echo
retains the descriptor. Using that object as a name raises. The final
roots include the pending exception *and* the saved descriptor.
[HookFollowSafety.v](../theories/Palladium/HookFollowSafety.v) checks
the effect of a sweep with those roots. No class edge is needed to keep
14 alive. Here “None” in the saved-result column means no saved root.

[HookClients.v](../examples/c_functions/HookClients.v) uses only the
public contract of the reader, hiding its private state. For the
implementation proof, [HookCallbacks.v](../examples/c_functions/HookCallbacks.v)
links the Python frames, descriptor and fallback services and generated C.
[HookHistory.v](../examples/c_functions/HookHistory.v) identifies the
individual paths, and [HookVerification.v](../examples/c_functions/HookVerification.v)
checks one invocation. [HookPhases.v](../examples/c_functions/HookPhases.v)
and [HookSequence.v](../examples/c_functions/HookSequence.v) carry the
actual native state across the second invocation. The final log
contains exactly the saved identity when present. If the first
lookup raised, even the native allocation history is unchanged.

## Holding an earlier argument

In [`pick(obj.field, use(obj.field))`](palladium.md#an-object-on-the-operand-stack),
the first read can remove the only heap edge to descriptor 14.
The outer call still needs it while evaluating the second
argument. [OperandHistory.v](../examples/c_functions/OperandHistory.v)
proves that the mixed stack reaches the dispatch of `use(13)`
with 14 and callable 22 in its suspended frame. That frame stays
intact until the inner result is ready, including when the inner
result is a pending error.

| Starting state | Echo retains, in call order | Final result |
| --- | --- | --- |
| Getter installed, `use` is Echo | 14, 13 | Returns 14 |
| Getter installed, `use` is non-callable | 14 | Raises 7 |
| Getter raises | None | Raises 7 |
| Getter already removed, `use` is Echo | 13 | Returns 13 |
| Getter already removed, `use` is non-callable | None | Raises 7 |

[OperandVerification.v](../examples/c_functions/OperandVerification.v)
links the frames to the generated Echo. The result includes a
terminating execution, safety and the exact private increment log.
One pair of scratch slots suffices since the two C invocations run
in succession. The formal world represents the picker implementation
by dispatch state and uses one error identity for these failure cases.

[The native regression](../examples/c_functions/check_c_functions.py)
uses a data descriptor that replaces the class entry and assigns
`pick.__code__` during the first read. A weak reference and the
profiling hook check that the old descriptor is alive during the
second call. The test distinguishes a failing getter from calling
a non-callable. It clears tracebacks before checking collection.

## Choosing between two reads

[The caller](palladium.md#reading-twice-through-a-suspended-caller)
evaluates `pick(read(x, "field"), read(x, "field"))`. The installed
two-argument reader can request a descriptor getter. The getter
replaces the class entry, then either calls the generated
`client_echo` on descriptor 14 or raises before entering C.
The table starts with that descriptor installed.

| Reader | Picker | Outcome | Increment log | Descriptor after tracing |
| --- | --- | --- | --- | --- |
| Attribute service | First | Returns 14 | 14 | Retained by result |
| Attribute service | Second | Returns 13 | 14 | Collected |
| Attribute service, raising getter | Either | Raises 7 | Empty | Collected |
| Alias of picker | First | Returns receiver 2 | Empty | Retained by class |
| Alias of picker | Second | Returns literal 6 | Empty | Retained by class |

[FrameTailCallbacks.v](../examples/c_functions/FrameTailCallbacks.v)
installs the generated methods alongside Python frames and a service
that can request another call. [ProjectedMember.v](../theories/Palladium/ProjectedMember.v)
transfers the original readiness proof through the private native
state. [compiled_read_trace](../examples/c_functions/DoubleReadHistory.v)
gives an equivalence to the specific Echo call in the post-edit world
on the path that enters C. Other paths leave the C state unchanged.

[compiled_read_verified](../examples/c_functions/DoubleReadVerification.v)
combines the guarded source behavior, the log, the graph facts and
safety from the initialized machine with a terminating run. The log
records the argument to the simulated reference increment import.
It holds no graph root. In particular, Echo retains 14 even when the
picker returns 13 and the old descriptor becomes collectible.
The [native regression](../examples/c_functions/check_c_functions.py)
checks both identities, the order of callbacks, and survival through
a weak reference after dropping the result.

### Every choice of reader and picker

[all_readers_verified](../examples/c_functions/DoubleReadAgreement.v)
covers every live choice of `pick`, `read` and `x`, including aliases
and objects of the wrong arity, in this particular registry. It
proves safety and constructs a finite execution with the result and
state predicted by [ReadProgram.both](../theories/Palladium/DoubleReadProgram.v).
With the methods installed and room for a pair of C scratch slots,
`guard_equivalence` proves both directions between a completed
checked frame and a matching generated run. For the recognized
reader, `generated_read_summary` gives the same equivalence with
the source expression `pick(x.field, x.field)`.

The bound follows from the single class change in this graph.
[ProgramBounds.v](../examples/c_functions/ProgramBounds.v)
composes private logs and takes the maximum scratch requirement
of sequential operands. [DoubleReadBounds.v](../examples/c_functions/DoubleReadBounds.v)
shows exactly when Echo runs. For example, the unary Echo supplied
as the picker rejects two arguments after the getter has retained 14
and changed the class. Supplying Echo as the reader fails before
either effect. Passing `getattr` in both positions also commits the
change before the outer call rejects a non-string name. The abstract
registry uses the same error identity for arity and name errors.

## Calling the getter twice

[The eager default example](palladium.md#when-a-default-can-raise)
has two callable arguments. Its checked Python frame evaluates
`read(x, key, make(x, "field"))`. An inner lookup can replace the
class entry before `read` starts. The [assembled stack](../examples/c_functions/EagerMethods.v)
uses Python frames for the caller, the data descriptor and the
first-argument picker. The attribute services run on the same stack.
The [Iris proof](../examples/c_functions/EagerCallbacks.v) links
them to the generated C methods.

Suppose the descriptor returns itself through `client_echo`, and
`make` is `getattr`. The initialized stack gives these outcomes.

| Outer call | Result | Arguments to Echo in order |
| --- | --- | --- |
| `getattr(x, "target", default)` on a miss | The original descriptor | Descriptor |
| `getattr(x, x, default)` | Error from the name check | Descriptor |
| Unbound getter called as `read(x, "target", default)` | The receiver | Descriptor, receiver |

The last row is a legal way to pass a three-argument Python function
as `read`. Its first parameter now receives the receiver. The private
log records the arguments to the increment import in reverse order,
so the last row gives `[2, 14]`. Only `client_echo` executes C here.
The services model Python lookup and exception filtering. Reference
increments at the import boundary are simulated.

[TracedBounds.v](../examples/c_functions/TracedBounds.v) composes
sequential native leaves by concatenating their logs and reusing
scratch space. The [maker and outer dispatch proof](../examples/c_functions/EagerBounds.v)
covers every live choice of the four arguments in this registry.
[checked_eager_exact](../examples/c_functions/EagerVerification.v)
identifies the completions of the checked Python frame with generated
runs given linked methods and one free pair of C slots.
`eager_verified` establishes safety and constructs a terminating run
from the initialized machine. Its postcondition preserves the
[public graph guarantees](../theories/Palladium/EagerSafety.v)
and determines the log even when the outer call raises.

[EagerOptimized.v](../examples/c_functions/EagerOptimized.v)
transfers the generated proof to the
[three-argument shortcut](palladium.md#choosing-the-optional-lookup-after-the-default-runs).
When both saved callables are `getattr`, `generated_fields_exact`
compares two slot operations with the mixed stack. Its name
premise applies only to worlds reached after the first call
succeeds. If that call raises, the outer filter does not run.

## Reinstalling a getter

[The two-call block](palladium.md#a-getter-changes-the-next-call)
keeps the results of two copies of `pick(obj.field, use(obj.field))`
and returns `obj`. The unchanged names and values at entry make it
tempting to discard both results. In this example `use` is Echo.

| Lifetimes during the block | Echo retains in call order | Outcome |
| --- | --- | --- |
| Both result locals remain live | 14, 13, 13 | Returns the receiver 2 |
| Discard with caller pins on 14 and 13 | 14, 13, 13 | Returns 2 |
| Discard with a pin only on 13 | 14, 13 | The second getter raises 7 |

[OperandProjection.v](../examples/c_functions/OperandProjection.v)
reuses the public prediction while keeping the retain history and
C state private. [OperandPairHistory.v](../examples/c_functions/OperandPairHistory.v)
composes two real runs of the mixed `sample` participant, skipping
the second on failure. The runs share one pair of stack slots.
The [single-job proof below](#locals-after-a-late-failure) gives an
operational interpretation of that composition.

[OperandStorage.v](../examples/c_functions/OperandStorage.v) proves
the layout selection in the larger world.
[OperandChecks.v](../examples/c_functions/OperandChecks.v) exhibits
a compact execution and checks the log of every compact completion
when the pins are sufficient. The last row is an explicit execution
of the rejected layout. Its release step restores the descriptor
with a failing getter. The model expresses this as a public state
change without additional calls into C.

The [native test](../examples/c_functions/check_c_functions.py)
uses `__del__` to reinstall the same descriptor and restore the old
picker. Dropping the unpinned result between statements runs that
cleanup early. With lexical storage, the test also observes cleanup
at function exit. The lexical relation stops at the return value,
before final disposal of the frame. With a caller pin, cleanup waits
for the caller to release it.

## Locals after a late failure

[HeldClient.v](../examples/c_functions/HeldClient.v) links both
storage choices for the two-call block to the result of one
[shared-stack job](palladium.md#retaining-locals-through-later-calls).
The job retains its result slots through the last call. The comparison
projects them away at the end.

`late_exception_verified n` starts from the initialized Caesium
state and runs a longer job. The getter unlinks the descriptor
and retains 14 through Echo. The first successful `use` retains
13, but the picker returns 14. Each of `n` further successful calls
saves 13. A final non-callable `use` raises 7. This explains the
difference between the two newest-first lists at failure.

| Observation | Contents |
| --- | --- |
| Earlier results still in the frame | `n` copies of 13 followed by 14 |
| Echo retain history | `n + 1` copies of 13 followed by 14 |

[HeldHistory.v](../examples/c_functions/HeldHistory.v) proves
that a single pair of C stack slots suffices for any finite run
of these sequential requests.
[HeldVerification.v](../examples/c_functions/HeldVerification.v)
supplies both a terminating execution and safety for every
execution, including the pending indicator, private C state
and logical roots at the observation point.

The [native check](../examples/c_functions/check_c_functions.py)
uses 0, 1 and 31 additional aliases. It observes the Echo calls
with a profiler, catches the final `TypeError` and checks that
removing just the earliest saved result lets the descriptor's
weak reference die. The native check stores results in a Python
list and clears the traceback. The proof observes a frame with
an exception still pending.

## Checking the source caller

[HeldLexical.v](../examples/c_functions/HeldLexical.v) starts
from a [lexical block](palladium.md#planning-calls-from-a-lexical-block)
with ordinary calls to `run(pick, obj, use)` and a final `return obj`.
`source_refinement` proves that observations of the public result and
world agree with the mixed execution for every finite sequence.
This requires the generated methods to be installed and space for
one pair of argument slots. Each nested Echo restores those bytes.
Fresh allocation records and the retain history remain private.

`lexical_late` instantiates that result with the final non-callable
operand. The observation is exactly error 7 in the changed world.
`lexical_safe` gives the separate machine safety proof. It retains
both possible `use` operands even when the program never reads one.

## Calling the returned object

The [overwrite example](palladium.md#learning-a-result-identity)
supplies Echo as `use` and tries to call the object returned by
`use(obj)`. The second call passes the callee to itself.

| Initial `obj` | Generated Echo entries | Saved results | Exit |
| --- | --- | --- | --- |
| Echo itself | Two | Two independent roots for 8 | Returns 8 |
| Non-callable receiver | One | One root for 2 | Raises 7 |

[HeldBound.v](../examples/c_functions/HeldBound.v) transfers
a per-call capacity bound through sequential calls.
[HeldAliasHistory.v](../examples/c_functions/HeldAliasHistory.v)
uses that bound to show that each public outcome has a matching
C execution. The generated Echo rule only applies when the
dispatch actually selects Echo.

[`saved_alias_verified`](../examples/c_functions/HeldAliasClient.v)
combines this correspondence with a terminating witness, safety,
the exact retain history and reachability of the saved roots.
The [native test](../examples/c_functions/check_c_functions.py)
checks both profiler counts. On failure, the traceback also shows
that the overwritten local held the non-callable receiver.

## What crosses the boundary

The [shared stack](interop.md#the-shared-stack) maintains one sequence of
suspended Python frames and native calls. In these examples Echo and
Relay use their generated [C function bodies](../examples/c_functions/c_functions.c).
Relay calls `PyObject_CallNoArgs` on its argument and passes back the
result or pending exception. [CallbackBridge.v](../examples/c_functions/CallbackBridge.v)
treats that API and `Py_IncRef` as imports. The former dispatches an
actual nested call on the stack. The latter transfers a reference
and can record it in private state. The log observes that import,
so it does not count every logical root or read a CPython refcount.

To reuse the proof with a new Python host, establish three properties.

1. Show how to extend the host with private data and project its
   steps back to the public state. [ServiceCallbacks.v](../examples/c_functions/ServiceCallbacks.v)
   gives `project_service_calls` for complete executions. The public
   world includes the mutations made during callbacks.
2. Link each host entry against the recursive calling contract.
   [ServiceLink.v](../examples/c_functions/ServiceLink.v) supplies the
   generated methods, imports and fallback. The ownership proof keeps
   argument loans, result roots and pending exceptions separate.
3. For a witness of completion, prove a bound on simultaneously
   active C methods and supply enough space. Use
   [CallbackBounds.v](../examples/c_functions/CallbackBounds.v) for
   nested calls, [SequenceBounds.v](../examples/c_functions/SequenceBounds.v)
   for consecutive calls and [TraceBounds.v](../examples/c_functions/TraceBounds.v)
   for effect summaries. `realize_service_calls` constructs a matching
   generated execution under its space premise.

The concrete examples start with the [linked table and empty C heap](../examples/c_functions/MixedPrograms.v).
Iris adequacy rules out stuck states and constrains every completion.
A witness establishes that one run completes. Stack allocation can
still diverge. [Native history preservation](interop.md#repeated-crossings-of-the-language-boundary)
keeps the table, heap bytes and existing allocation records intact
while allowing new records for freed slots.

## Choosing the implementation at each call

Take [the same Python caller](palladium.md#choosing-python-or-native-callbacks)
with a chain of thunks. It runs `return fn(x)` with Relay and the
outer thunk. Each thunk calls Relay on the next one. At the end
either Echo returns argument 11 or Relay tries to call object 8 and
raises. The latter path has no increment event to reveal how many
native bodies ran.

[PolicySafety.v](../examples/c_functions/PolicySafety.v) gives the
caller its original public contract for any choice of Python or
generated C at each unary callback. [PolicyClient.v](../examples/c_functions/PolicyClient.v)
also proves both directions of the terminating execution comparison
for this caller, assuming a linked table and enough free stack
space. The private histories can differ. Every completed generated
callback adds exactly [two allocation records](../examples/c_functions/PolicyAllocations.v)
for its released argument slots. Only a generated Echo adds an
increment event. Python Echo still returns an owned reference.

At depth 20 the test builds 21 thunks. The alternating policy chooses
C for odd thunk indices and Python for even ones. It uses C for Echo
and Python for Relay on object 8.

| Policy | Native entries on success | Native entries on failure | Retained on success |
| --- | ---: | ---: | --- |
| Python only | 0 | 0 | No increment event |
| Alternating | 11 | 10 | 11 |
| Native only | 22 | 22 | 11 |

Here every native caller stays suspended until the leaf answers.
The [count of native entries](../examples/c_functions/PolicyCost.v)
is therefore also a sufficient number of simultaneously available
argument pairs. [PolicyCases.v](../examples/c_functions/PolicyCases.v)
checks both depth-20 runs and proves the formula for any depth within
the address bound. The [native test](../examples/c_functions/check_c_functions.py)
checks profiler entry and unwind order, traceback origin and ownership
at depths 0, 1, 2 and 20. The allocation records belong to Caesium.
The native test observes CPython function boundaries.

## A getter changes dispatch

For [`return use(use(x).trigger)`](palladium.md#changing-implementations-during-argument-evaluation),
the outer call captures `use` before the inner one runs. The getter
then updates a namespace. Both calls can have identical arguments and
still use different implementations. The [compiled client](../examples/c_functions/RoutedClient.v)
records the namespace at each generated Echo increment. The two
success cases with a single increment are distinguishable.

| Python before the getter | Python after the getter | Native entries on success | Native entries if the getter raises |
| --- | --- | --- | --- |
| Yes | Yes | None | None |
| Yes | No | After | None |
| No | Yes | Before | Before |
| No | No | Before and after | Before |

[RoutedCases.v](../examples/c_functions/RoutedCases.v) rules out
choosing the outer implementation too early. The stale choice in
the second row predicts no native entry on success. Every completed
execution has one. [CallSpace.v](../examples/c_functions/CallSpace.v)
proves that the two entries in the last row can reuse space for
one pair of C arguments. They still leave four distinct allocation
records.

The source proof is independent of the handle layout and dispatch
policy. [PolicyOpen.v](../examples/c_functions/PolicyOpen.v) connects
it to checked, normalized Python frames executing on the same stack
as the generated C bodies. [RoutedHistory.v](../examples/c_functions/RoutedHistory.v)
tracks the private history. A getter failure leaves the namespace
updated, skips the outer call and propagates the pending exception.
The [native companion](../examples/c_functions/check_c_functions.py)
uses a stable Python callable to select an Echo body at each invocation.
It profiles C entries and checks result or exception identity. It
releases the traceback before checking the final reference count,
since the traceback itself can retain the receiver.

## Returning from a manager

The [saved-exit example](palladium.md#replacing-the-exit-in-a-getter)
also uses Echo. A successful body returns the manager object through
Echo. The saved Python method can then call Echo on `None` or on the
body's exception. Both calls execute in the same world. When a call
is rejected the corresponding fallback raises the error for the
currently visible handler.

[ManagerCallbacks.v](../examples/c_functions/ManagerCallbacks.v)
installs the generated C methods and lowers the Python frames to
temporaries. `compiled_manager_project` relates whole completed
activations to the same public `with_context` relation as the abstract
example. [ManagerClient.v](../examples/c_functions/ManagerClient.v)
gives an Iris proof of that contract for this actual binding.
`checked_manager_client` hides the concrete memory and recorded
increments. The handler resources, output ownership and final public
world remain available for further client reasoning.

[ManagerVerification.v](../examples/c_functions/ManagerVerification.v)
proves `compiled_manager_verified` for all six cases, with either
outcome of the first getter and with the replacement already installed.
One free native frame suffices for a completion. In `BodyReturns`
the body increments the receiver, then the exit increments `None`.
Both increments are visible in the final log, newest first, even
though the two native activations can reuse the same space.
In `TruthRejects` Echo increments exception 13 before the truth
test raises 16. The final log still records 13.

[ManagerBounds.v](../examples/c_functions/ManagerBounds.v) combines
histories by taking the maximum space requirement of consecutive
calls. [ManagerRetains.v](../examples/c_functions/ManagerRetains.v)
uses the [Python method reductions](../theories/Palladium/ManagerReductions.v)
to distinguish Echo from the fallback. [ManagerReduction.v](../examples/c_functions/ManagerReduction.v)
checks capture, entry and final cleanup, and [ManagerHistory.v](../examples/c_functions/ManagerHistory.v)
assembles the individual histories. The history result for every
completion holds without the space premise.

### Reading the field before entry

The [two checked statements](palladium.md#checking-the-manager-expression)
run their header and suite on this same stack. In
[WithBindings.v](../examples/c_functions/WithBindings.v), `statement_runs`
relates completed executions to the named statements.
[WithContract.v](../examples/c_functions/WithContract.v) proves their
public Iris contract across the generated methods.
[WithHistory.v](../examples/c_functions/WithHistory.v) composes the
header and manager histories and skips the second action if the
header fails.

With a successful getter and Echo as the body,
[`statement_comparison`](../examples/c_functions/WithVerification.v)
exhibits both runs from the initial C state.

| Statement | Exit saved | Retains, newest first | Completion |
| --- | --- | --- | --- |
| `with x as x: return body(x)` | 5 | `[12, 2]` | Return 2 |
| `with x.field as x: return body(x)` | 14 | `[2]` | Raise 13 |

Each log records the actual increment imports. In the second run
Echo already retained 2 when the replacement exit failed. The
statement releases both the bound local and the discarded answer
through the logical ownership protocol. The private history records
increments only, so it cannot be used as a count of live roots.

### Continuing after suppression

For [two blocks](palladium.md#when-a-suppressed-exception-resumes-execution)
[CompiledSuppression.v](../examples/c_functions/CompiledSuppression.v)
applies the same client proof to this binding.
[SuppressionHistory.v](../examples/c_functions/SuppressionHistory.v)
adds the second space requirement only when the first call suppresses
an exception. In this example the second block then needs no native
space. It sees the new class and fails before entering C.
[`compiled_twice_verified`](../examples/c_functions/SuppressionVerification.v)
proves safety and exhibits a completed run. On the resumed path
the pending error is 17 and the only increment recorded is for 13,
the exception handled in the first block.

### Rebinding a local before catching an error

[StatementVerification.v](../examples/c_functions/StatementVerification.v)
runs the [nested assignments](palladium.md#following-a-rebound-local-through-suppression)
and [bare handler](palladium.md#calling-from-a-bare-exception-handler)
on the same mixed machine as the generated C Echo. Each execution
starts from the linked method table. The table and existing heap
bytes survive the calls.

| Path | Echo arguments in execution order | Caller sees |
| --- | --- | --- |
| Inner exit raises and the saved outer exit suppresses | 6, 13, 6 | Returns 6 |
| Inner entry raises and the saved outer exit suppresses | 13, 2 | Returns 2 |
| Entry raises 13 and the handler returns its input through Echo | 13 | Returns 13 with a clear indicator |
| Exit raises after Echo and the handler also raises | 6 | Pending 17 with `x` still bound to 6 |

[ShadowHistory.v](../examples/c_functions/ShadowHistory.v) and
[RescueHistory.v](../examples/c_functions/RescueHistory.v) record
increments newest first. An abandoned answer still contributes its
increment. These records describe calls to the imported `Py_IncRef`.
They give no final physical reference counts.
[StatementSafety.v](../examples/c_functions/StatementSafety.v) needs
room for one native frame to exhibit each run. The all-runs safety
proof works without a capacity assumption.

The [statement contract](../examples/c_functions/StatementContract.v)
hides the memory, log and installation proof. A client keeps the
public result and roots for the **updated** local vector.
[StatementBindings.v](../examples/c_functions/StatementBindings.v)
checks the implementation at every handler stack. A callee may
observe which exception is active. A failing fallback raises its
modeled exception without entering C. The dynamic descriptor and
fallback relations and the native imports remain explicit assumptions.

### Calling from finally

[FinallyVerification.v](../examples/c_functions/FinallyVerification.v)
links the [three cleanup programs](palladium.md#returning-through-finally)
to generated C Echo. On a normal path where both body and cleanup
return the manager, the native increments in execution order are 2,
12 and 2. The middle call comes from the saved exit with the `None`
object. The caller receives one result root to 2.

If exit raises after `echo(x)` returns field 6, the first increment
still happened. A rejecting cleanup can replace the error by 17.
If cleanup catches 17 and executes `return echo(x)`, the history
contains two increments on 6 and the caller sees a clear indicator.
[FinallyHistory.v](../examples/c_functions/FinallyHistory.v) composes
these histories for an arbitrary earlier log. Each call has already
released its native stack space when the next one starts. A single
available frame suffices to exhibit a complete execution.

The [native test](../examples/c_functions/check_c_functions.py)
also checks the observed local binding, active exception and returned
or raised object on CPython. The test uses the same C Echo for the
body and successful retry. The rejecting callee inspects
`sys.exception()` in Python.

[RaiseVerification.v](../examples/c_functions/RaiseVerification.v)
uses the same increment history as the bare handler. The difference
is an additional [bare raise](palladium.md#bare-raise) in cleanup.
After entry raises 13, a retry with Echo on that same identity still
increments it. The caller sees pending 13 instead of a returned
object. [RaiseHistory.v](../examples/c_functions/RaiseHistory.v)
proves that re-raising itself makes no C call. If the retry raises
17 while handling 13, cleanup propagates 17.

### Calling from except clauses

The [ordered handlers](palladium.md#checking-except-clauses) have an
expression such as `except echo(second)` as the next guard. Echo
runs only when the protected statement raises and every earlier
guard misses. The [proved histories](../examples/c_functions/CatchRetains.v)
make the order observable. The numbers below identify objects passed
to the C import `Py_IncRef`, listed in execution order.

| Case | Echo retains | Outcome |
| --- | --- | --- |
| Protected call succeeds | 13 | Returns the argument without testing either guard |
| First guard matches the exact class | 31, 13 | Returns the caught object |
| A tuple contains a matching base class | 34, 13 | Returns the caught object |
| Second guard matches | 32, 30, 30 | Returns the second class |
| Neither guard matches | 35, 32 | Propagates 13 |
| Tuple includes an invalid member after a match | 36 | Raises 16 with context 13 |
| Nested tuple | 37 | Raises 16 with context 13 |
| First guard raises | None | Raises 17 with context 13 |

The two increments on 30 come from separate calls. The guard
temporarily owns the class object. The selected suite calls Echo
again to obtain a new result reference. If validation raises, the
guard's increment remains in the log after its temporary is released.
The [native regression](../examples/c_functions/check_c_functions.py)
also distinguishes exception normalization from the match itself.

[CatchCallbacks.v](../examples/c_functions/CatchCallbacks.v)
allows the fallback for an unregistered callee to install an
exception context. [CatchBindings.v](../examples/c_functions/CatchBindings.v)
maps completed executions back to the public statement, and
[CatchContract.v](../examples/c_functions/CatchContract.v) proves
the Iris client contract. The native Echo body executes in Caesium.
The fallback and invalid-target error remain modeled services.

[CatchHistory.v](../examples/c_functions/CatchHistory.v) composes
only the selected paths. [CompiledHistory.v](../examples/c_functions/CompiledHistory.v)
retains the exact history without fixing fresh addresses.
[CatchVerification.v](../examples/c_functions/CatchVerification.v)
proves safety for every linked initial state and a witness for every
case from the example's initial C state. One pair of argument slots
suffices because each native call finishes before the next starts.
The final C function table and live heap agree with their initial
values. Allocation records may grow.

### Owning the context after a handler

[ContextCapture.v](../examples/c_functions/ContextCapture.v)
follows the typed handler with an abstract transfer of the pending
exception to the caller. On failure the caller runs the generated
[context getter](../examples/fields/fields.c) in the same Caesium
state as Echo. [ContextBinding.v](../examples/c_functions/ContextBinding.v)
models its `PyException_GetContext` import as a read of the stored
field. A null pointer means the exception has no context. It does
not raise a new error.

[UnaryReader.v](../examples/c_functions/UnaryReader.v) checks the
receiver argument, temporary slot and release in Caesium.
[ReadContextSafety.v](../examples/c_functions/ReadContextSafety.v)
proves `generated_report_verified` for all eight paths. Every
completed execution projects to the [public report](palladium.md#taking-the-escaping-exception).
One pair of pointer slots suffices for a witness because the getter
runs after the last Echo call. The proof also covers allocation
failure, which can loop in this machine.

The [native checker](../examples/c_functions/check_c_functions.py)
accepts `fields.so` after `c_functions.so` and `state.so`. It
additionally clears the context field and checks that the returned
reference still identifies the original exception until released.

### An exception local through cleanup

[CatchLocalVerification.v](../examples/c_functions/CatchLocalVerification.v)
uses code object 41 for the [two handlers that bind `err`](palladium.md#binding-the-caught-exception).
The caller has no input reference to exception 13. It can still
receive a new reference to 13 from `return use(err)` when `use`
is C Echo. The cleanup call runs before the handler clears its local.

| Selected path | Echo retains in execution order | Result |
| --- | --- | --- |
| Body and cleanup succeed | 31, 13, 13 | Returns 13 |
| Body raises | 31, 13 | Raises 17 |
| Cleanup discards a saved return by raising | 31, 13 | Raises 17 |
| Second clause re-raises | 32, 30, 13 | Re-raises 13 |
| Cleanup replaces a re-raise | 32, 30 | Raises 17 |
| Neither guard matches | 32, 32 | Re-raises 13 |

The [histories](../examples/c_functions/CatchLocalHistory.v) can
agree even when different callbacks raise. The [native check](../examples/c_functions/check_c_functions.py)
also samples the handler's locals and `sys.exception()` on each
Echo call. In the body-failure case, cleanup receives 13 while
17 is active. It observes that `err` has been cleared at function
exit on every path. The formal safety proof and execution witness
use the generated Echo body with the same import assumptions as
the other ordered handlers.

### Clearing the stored context

[ClearContextSafety.v](../examples/c_functions/ClearContextSafety.v)
runs all six cases with the generated Echo, context getter and
context setter in one function table. The getter and setter run
after the handler's local is gone. The setter takes a null pointer,
including when the getter itself returned null. On a normal return
neither field operation runs.

[HelperMachine.v](../examples/c_functions/HelperMachine.v) and
[HelperSlots.v](../examples/c_functions/HelperSlots.v) share the
argument allocation, import, release and result rules across
readers and writers. [BinaryForward.v](../examples/c_functions/BinaryForward.v)
checks the two pointer loads and the discarded void result.
[ClearBinding.v](../examples/c_functions/ClearBinding.v) models
the stored-field update, assuming no immediate finalizer.
[ContextRemoval.v](../examples/c_functions/ContextRemoval.v)
records both slot histories and projects all completed calls to
the [public proof](palladium.md#keeping-an-exception-after-clearing-its-context-link).

With all three libraries loaded, the native test uses a weak reference
to observe the lifetime of the original error. It discards traceback
cycles before clearing the context. The error survives collection
until the getter's owned reference is released.

### Nested handlers in a single native history

[NestedHandler.v](../examples/c_functions/NestedHandler.v)
runs both [nested handlers](palladium.md#nesting-typed-handlers)
with generated Echo. `generated_public_suite` gives the same
public Iris contract for any checked suite in this profile. Its
proof projects concrete callbacks, including the context link
installed by the second failure. As in the earlier examples, the
failing callback is supplied by an abstract fallback service.

The [native history](../examples/c_functions/LayeredHistory.v)
starts with two Echo calls. They retain the two exception targets.
If the inner handler matches, Echo retains 17 as a normal value.
Cleanup either calls Echo with 13, even when 17 is active, or
uses bare `raise` without a native call.

[LayeredVerification.v](../examples/c_functions/LayeredVerification.v)
proves both an execution witness and all-run safety for ten cases.
The witness requires space for a single Echo call because the calls
run in sequence. `layered_projected_exit` removes the C state and
log from any completed execution and reconstructs a completion of
the abstract job. The [native check](../examples/c_functions/check_c_functions.py)
also observes `sys.exception()` and the handler's local slots at
each C call. Both exception targets have disappeared on exit.

### Reading a slot after a callback fails

[WriteVerification.v](../examples/c_functions/WriteVerification.v)
runs the [assignment example](palladium.md#writing-a-local-inside-a-handler)
with generated Echo. `write_generated_exit` reconstructs the public
execution and applies its slot theorem. `current` changes only if
the right-hand side succeeded. The proof also covers a callback
returning the very object already in `current`.

[AssignHistory.v](../examples/c_functions/AssignHistory.v)
composes an expression with the job that sees its effects.
[WriteHistory.v](../examples/c_functions/WriteHistory.v) checks the
actual order of calls. [SuiteClient.v](../examples/c_functions/SuiteClient.v)
shares the execution, erasure and safety arguments with the nested
handler example. The native checker samples the current value,
active exception and temporary slots at each C call. A separate
check uses a weak reference to the previous value, omitting other
owners and removing traceback references before collection.

[WriteOwnership.v](../examples/c_functions/WriteOwnership.v)
proves `compiled_write_owned` with the same graph postcondition
as the abstract job. The `saved_private` lemma recovers the
private machine token, including the history and C memory, plus
the restored handler stack. The graph accounts for aliases
and any extra owners a caller might retain through the failure.

### Reusing a slot while an exception is active

[StoredClient.v](../examples/c_functions/StoredClient.v) runs the
inner block from [the temporary lifetime example](palladium.md#when-a-temporary-can-be-dropped)
while the handler for 13 is active. The next failure sees that
handler and raises 17 with context 13. On the success path, Echo
runs four times. `stored_echo_verified` compares the lexical Flow
program with the mixed machine on both possible and required outcomes.
The given initial C state supplies one scratch slot for the completion
witness. `compiled_slot_safe` proves safety separately.

The public proof `compiled_slot_binding` also retains an independent
caller reference to each identity whose release could be observed.
The concrete history records Echo's increments. It does not execute
CPython's finalizer machinery.

[SelectedClient.v](../examples/c_functions/SelectedClient.v) checks
the same program using the [inferred pin set](palladium.md#choosing-a-slot-layout).
`inferred_slot_binding` uses those caller roots and retains them
through either exit. `inferred_echo_verified` compares the chosen
plan's observations with executions of the generated client and
proves safety from the initial graph with those roots. A call
that must fail before overwriting the original slot needs no
independent pin for its old value.

[The native test](../examples/c_functions/check_c_functions.py)
makes a reference-counting difference visible. A destructor sets
`replacement.__context__` to the active error. A weak reference
tracks the old object when the next callback runs.

| Representation | Caller keeps the old object | What the next callback sees |
| --- | --- | --- |
| Lexical, with an explicit extra local | Either | Old object live, context unset |
| Compact slots | Yes | Old object live, context unset |
| Compact slots | No | Old object gone, context set |

The last row is the counterexample excluded by the proof. This
observation concerns the tested CPython build. Other runtimes may
schedule cleanup differently.

### Rebinding inside a manager

In [the body with two bindings for `err`](palladium.md#rebinding-a-caught-name),
both manager methods run Python frames and call the same generated C
Echo as the outer body. [GeneratedHandler.v](../examples/c_functions/GeneratedHandler.v)
lifts the public typing premises through the private C state for all
three handler examples. [ReboundBinding.v](../examples/c_functions/ReboundBinding.v)
uses checked Python frames for the two methods.

| Exit decision | Echo retains in execution order | Result |
| --- | --- | --- |
| Propagate | 6, 13, 6 | Raises 13 |
| Suppress | 6, 13, 6, 6 | Returns 6 |

[ScopeHistory.v](../examples/c_functions/ScopeHistory.v) threads the
private state through acquisition, capture, entry, the body, exit and
any continuation. The [method proofs](../examples/c_functions/ReboundMethods.v)
reduce each Python frame to the Echo call it makes. The [combined history](../examples/c_functions/ReboundHistory.v)
distinguishes the call after suppression from the unconditional cleanup.

[ReboundVerification.v](../examples/c_functions/ReboundVerification.v)
proves safety and projects every completion to the abstract program
for any linked C state. With room for one Echo invocation, `rebound_compare`
also realizes every abstract completion, retaining the exact import
history. The [native test](../examples/c_functions/check_c_functions.py)
checks that `__exit__` receives the original exception and that the
handler discards the replacement local. It uses the real traceback.
The model uses a missing traceback, represented by the `None` object
at the method boundary.

### Calling a handler through Relay

Pass the [Python closure](palladium.md#running-a-statement-as-a-callback)
to C Relay. Its `PyObject_CallNoArgs` import suspends the generated
C body, leaving both argument slots live. The closure runs the
handler above, including nested generated Echo calls. On either
outcome Relay resumes, releases its slots and forwards the result.

[TaskCallbacks.v](../examples/c_functions/TaskCallbacks.v) requires
a proof that every callable job reached from this import preserves
live C allocations. [ReboundNative.v](../examples/c_functions/ReboundNative.v)
discharges that obligation using the handler history. The handler
can perform many consecutive Echo calls while only one is active
at a time. Allocator bookkeeping can change between them.

[ReboundNativeSafety.v](../examples/c_functions/ReboundNativeSafety.v)
proves safety on linked initial states. With space for Relay and
one Echo at the same time, `relay_manager_compare` proves that
each abstract return or exception has a generated execution, and
each generated completion projects to the public program. The
[native test](../examples/c_functions/check_c_functions.py)
profiles the corresponding C call, each Echo, then Relay's
`c_return` or `c_exception`.

### Returning an optional reference

[The Python reader](palladium.md#reading-a-handler-from-a-frame)
can select [`client_get_handled`](../examples/state/state.c) plus a
small adapter. This generated C function forwards a call to
`PyErr_GetHandledException`. A null pointer here means that no
exception is being handled. Treating it as a failed object call
would lose the distinction between an empty handler slot and
a pending exception.

[NullableReader.v](../examples/c_functions/NullableReader.v) uses
ordinary Caesium instructions and an external service that reads
the visible handler. Its return rule decodes a nullable pointer
using distinct, non-null object handles.
[NullaryForward.v](../examples/c_functions/NullaryForward.v)
checks the entry block of the generated helper, including the
absence of argument and local storage.
[NullableForward.v](../examples/c_functions/NullableForward.v)
counts five steps on completion, including entry and decoding.
Caesium can also loop on allocation failure.
[ForcedWP.v](../theories/Palladium/ForcedWP.v) proves safety in
both branches and classifies every completing run.

[HandledClient.v](../examples/c_functions/HandledClient.v) proves
the same Iris reader contract with an arbitrary pending indicator.
[HandledVerification.v](../examples/c_functions/HandledVerification.v)
relates all completed calls to the public program and proves
`getter_verified` for a concrete function table. A completion leaves
the C state unchanged. This verifies the generated helper with an
imported getter and a modeled adapter. The
[native test](../examples/c_functions/check_c_functions.py) compares
Python handler identities under nesting, restoration and rebinding.
Supplying `state.so` as a second library also runs the cases through
the helper and releases each non-null owned reference.

### Reading from a checked handler

[ReadDuringClient.v](../examples/c_functions/ReadDuringClient.v)
instantiates the reader in a [checked statement](palladium.md#reading-the-handler-during-cleanup).
The first read can happen inside a newly installed handler, while
the next one happens in `finally`. A raised exception during
recovery is active during cleanup. An ordinary return restores the
outer handler before cleanup. The exact result, surviving roots and
preserved C state follow from `read_and_cleanup_verified`. The proof
of `observed_client_projects` relates completions in both directions
with the public reader, including the case where the same identity
is caught and raised again. The [native checks](../examples/c_functions/check_c_functions.py)
record the visible exception on every call, including a failure in
cleanup itself.

[An additional client](../examples/c_functions/ReadManagerClient.v)
uses that C helper inside the Python methods of a
[context manager](palladium.md#reading-the-handler-in-a-context-manager).
The exit method sees the body's exception on the exceptional
path and otherwise sees the enclosing handler. The native test
also checks the order of entry, work, exit and truth conversion.
This first proof treats truth as an external effect. The linked
version in [ReadManagerVerdict.v](../examples/c_functions/ReadManagerVerdict.v)
runs a [Python truth method](palladium.md#running-a-python-truth-test-during-exit)
that reads the active exception using the generated getter.
It covers returning a Boolean, returning the active exception
as an invalid Boolean and raising from a nested call. Both proofs
use a missing traceback. The native test uses real tracebacks
and checks the exception context after truth conversion fails.

## Two generated helpers in one call

```python
relay(lambda: probe_manager(manager, work, old))
```

[ReadRelay.v](../examples/c_functions/ReadRelay.v) runs the
generated `client_relay` around the preceding manager. Entry
and exit both use `client_get_handled`, generated from a different
translation unit. The `reader_method_verified` theorem also runs
the getter inside `__bool__`. These calls run with the relay's two automatic
variables still allocated. The Python closure sees the enclosing
exception on entry and the failure of `work` on exit.

The resolver [checks the getter](../examples/c_functions/ReaderTable.v)
before exposing the closure. It requires a nullary helper with no
local slots and a return of the expected imported call. Unrelated
function bodies are unrestricted. The concrete theorem installs
the generated getter and relay in the same Caesium function table.
The two called services, `PyObject_CallNoArgs` and
`PyErr_GetHandledException`, still cross an import boundary.

[ReadRelaySafety.v](../examples/c_functions/ReadRelaySafety.v)
proves that every completed run gives the same result as the
[abstract relay](../theories/Palladium/ReaderRelay.v), including
propagated and replacement exceptions. The public theorem
`public_method_agrees` separately relates the checked method to
the abstract service without introducing a C state. Exactly the outer pair of
stack variables is allocated and released. All original allocation
records, heap bytes and function entries survive. Room for one
pair suffices to exhibit each corresponding run. Safety permits
Caesium's allocation failure loop. The native tests run the same
cases both directly and through the actual relay.

## More examples

| Python behavior | Consequence checked with generated C |
| --- | --- |
| [Checked nested calls](../examples/c_functions/NormalizedCallbacks.v) | [General safety](../examples/c_functions/NormalizedSafety.v) covers the lowered frames. [Arbitrary-depth relay](../examples/c_functions/NormalizedNested.v) needs space for `depth + 2` native methods to exhibit a run. |
| [Change a global inside a descriptor](../examples/c_functions/RelayHistory.v) | [The suspended relay](../examples/c_functions/NormalizedRelay.v) observes the nested result. The successful nested path uses two live native frames. |
| [Clear and retry](../examples/c_functions/RetryBounds.v) | [Recovery](../examples/c_functions/RelayRecovery.v) reuses frame space and the same function table. The clearing action is abstract. |
| [Pass a caught exception to a callback](../examples/c_functions/NormalizedHandler.v) | [Handler bounds](../examples/c_functions/HandlerBounds.v) and [the recovery proof](../examples/c_functions/RelayException.v) cover returning the exception itself and raising a replacement. |
| [Change defaults before binding a keyword](../examples/c_functions/KeywordCallbacks.v) | [Default history](../examples/c_functions/DefaultHistory.v) and [verification](../examples/c_functions/DefaultVerification.v) distinguish retaining object 12 from bypassing C after either descriptor fails. |
| [Short-circuit a nested argument](../examples/c_functions/FlowCallbacks.v) | [Lazy history](../examples/c_functions/LazyHistory.v) and [verification](../examples/c_functions/LazyVerification.v) show that an evaluated inner Echo leaves its increment even when the outer call fails its arity check. |
| [Select a descriptor getter](../examples/c_functions/FlowTailCallbacks.v) | [Getter history](../examples/c_functions/GetterHistory.v) and [verification](../examples/c_functions/GetterVerification.v) check liveness after class mutation and the exact C state when the getter raises. |
