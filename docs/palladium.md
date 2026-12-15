# Palladium

Palladium is a small untyped runtime language for experiments with
ownership and refinement types. Its machine executes operations on object
identities and a runtime world. The proofs use the same Iris object graph,
sequence storage and length contract as other SnakeEyes bindings.

Consider this program, with one input local `x`.

```python
y = x
f(y)
return len(x)
```

Its instruction form is `Copy 0 (Call f 0 (ReturnLength 1))`.
The copy pushes a local. Index 0 is now `y`, index 1 is `x`, and both
contain the same object identity. Each local owns one root. The mutable
payload permission stays with the original local until the callback
needs it.

## Lowering named operations

The same computation can be written with names.

```coq
NCopy "y" "x" (NCall f "y" (NReturnLength "x"))
```

[Named.v](../theories/Palladium/Named.v) executes named instructions
using two association lists. Object and scalar names are independent,
and lookup finds the most recent binding.
[Lowering.v](../theories/Palladium/Lowering.v) replaces names with
stack indices. It rejects any unbound name, even in an unreachable
branch. Successful lowering always passes `check_scope`.

[Simulation.v](../theories/Palladium/Simulation.v) proves that the
machines can match each other's steps, including the runtime's choice
among multiple legal successors. [Correspondence.v](../theories/Palladium/Correspondence.v)
preserves the step count, world and exception indicator in both
directions. `lower_adequacy` transfers Iris safety and any final-state
postcondition. [NamedExamples.v](../theories/Palladium/NamedExamples.v)
computes the indexed code and applies the corresponding Iris proof
for aliasing, shadowing, mutation, item retention and exception capture.

## What the examples prove

[Examples.v](../theories/Palladium/Examples.v) initializes a closed object
graph. The input is an instance of a sequence subclass with two entries
that reference the same item. The initial effective length slot reads
the stored payload. The profile uses 100 as its length limit and reserves
one exception instance. All five statements have Iris's
`adequate NotStuck` conclusion.

| Callback | Input | Result |
| --- | --- | --- |
| Preserves the world | Tuple | Returns 2 |
| Installs a length override on the subclass | Tuple | Returns 7 |
| Chooses an arbitrary new slot table | Tuple | Returns a value from 0 through 100, or raises |
| Appends the receiver to itself through `y` | List | Returns 3 through `x` |
| Raises | Tuple | Propagates the callback error immediately |

[Counterexamples.v](../theories/Palladium/Counterexamples.v) constructs
operational traces. The arbitrary replacement can return 2 or 7, and
deleting the slot raises. The list mutation returns 3. Using the safety
theorem, `reject_stale_typing` rules out an initialization-independent
typing derivation that predicts 2 after either the arbitrary slot change
or the list mutation.

## Saving and using a length

Object locals and scalar registers have separate stacks. Both use
zero-based indices from the top. `BindLength i next` reads the length
of local `i` and pushes its integer result. A raised exception exits
before `next`. `IfZero i yes no` tests register `i`, and
`ReturnScalar i` returns the saved integer. An unbound register is stuck.
The instructions form a finite syntax tree with explicit branches.

[Measurements.v](../theories/Palladium/Measurements.v) checks this
sequence with an arbitrary continuation.

```text
Copy 0 (BindLength 1 (Call f 0 (BindLength 1 tail)))
```

Both measurements use `x`. The callback receives the alias `y`.
[RegisterExamples.v](../theories/Palladium/RegisterExamples.v) proves
the following results from the initial graph.

| Callback | Register 1, saved before the call | Register 0, read after the call |
| --- | --- | --- |
| Append the list to itself | 2 | 3 |
| Install an override on the tuple subclass | 2 | 7 |

For a callback that arbitrarily changes the slot table,
`classify_length` returns −1 for a zero length, returns a positive
length unchanged, and propagates a failed length lookup. Here −1 is a
normal scalar result. [BranchExamples.v](../theories/Palladium/BranchExamples.v)
exhibits executions for all three cases.

[Scalars.v](../theories/Palladium/Scalars.v) gives typed continuation
rules for exact and bounded values. The general `TyBindLength` rule
also allows the post-call local refinements to depend on the new value.
`TyIfZero` checks the two continuations under the corresponding equality
and inequality. [Tactics.v](../theories/Palladium/Tactics.v) provides
`palladium_step` for structural instructions and `palladium_call` for
applying a supplied callback rule.

## What remains in the heap

A program can prove a fact about the final machine state alongside
its return value. [StateExamples.v](../theories/Palladium/StateExamples.v)
returns the saved length 2 after each successful callback. The proofs
also inspect the following facts after the local roots have been released.

- The list at identity 3 now contains `[4, 4, 3]`. Its last entry is a
  reference to itself. The corresponding graph node exists and all
  entries are live.
- The tuple still contains `[4, 4]`. Its subclass now dispatches through
  the override that returns 7.
- The failed callback leaves a pending exception at identity 5. That
  object is live in the final heap.

`program_state_adequacy` uses Iris's strong adequacy theorem and the two
halves of the machine token to identify the actual final world.
`typed_state_adequacy` lets the proof combine the final runtime resources
and the program's postcondition to derive a statement about that world.

## Loading and retaining an object

`BindItem i n next` reads the published payload of object local `i`
at raw index `n`. On success it pushes the selected identity onto the
object stack with a fresh root. The type of `next` can depend on that
identity. [Items.v](../theories/Palladium/Items.v) proves agreement with
`Runtime.Indexed.array_read` and implements the ownership transfer
by promoting a structural borrow. The caller gets the full sequence
permission back before `next` starts.

This is a direct storage instruction. Its sequence profile requires a
published payload. Negative and out-of-range indices raise. Overloadable
Python subscription, including `__getitem__`, would need a separate
dispatch operation.

[Retention.v](../theories/Palladium/Retention.v) proves the following
program for any in-range item. The callback that clears the list releases
each displaced reference under the profile's deferred collection policy.
`InspectRecord` can step only if its argument is live.

```text
BindItem 0 0 (Call ClearList 1 (Call InspectRecord 0 (ReturnConstant 0)))
```

[ItemExamples.v](../theories/Palladium/ItemExamples.v) starts with
`[4, 4]`, loads identity 4, clears both entries and inspects the
independently rooted object. A failed read skips the entire continuation
and leaves the payload intact.

[FrameSweep.v](../theories/Palladium/FrameSweep.v) gives an optional
collection rule at a frame boundary. It requires the full record
permissions for the sweep candidates and protects every payload owner
with a local root. Additional roots are allowed.
[SweepExamples.v](../theories/Palladium/SweepExamples.v) reaches the
cleared frame, applies the sweep separately, and verifies the continuation
from the collected world. Keeping locals 4 and 3 and the reserved
exception 5 retires only the unrelated object 6. Omitting local 4 from
the root set retires 4 as well and makes `InspectRecord` stuck. The
machine does not insert collection steps implicitly.

## Returning an object

[ReturnObject.v](../theories/Palladium/ReturnObject.v) adds a result
channel to the runtime world of an object-valued frame. The instruction
`ReturnObject i` expands to two ordinary machine steps. First, publish
the identity held by local `i`. Then exit with integer status zero.
The identity itself never goes through a scalar register.
`decode_object_exact` proves that a successful return requires a full
channel and status zero. A raised exception requires an empty channel.

[ReturnTyping.v](../theories/Palladium/ReturnTyping.v) proves that the
caller gets one root on success even as the exiting frame drops all
local roots. When the call raises, the indicator keeps the exception
root. [ActionUpdate.v](../theories/Palladium/ActionUpdate.v) and
[ReturnResources.v](../theories/Palladium/ReturnResources.v) let the
[typing rules](../theories/Palladium/ReturnCalls.v) reuse existing
operation proofs while the channel is empty.
[ReturnSafety.v](../theories/Palladium/ReturnSafety.v) proves that the
returned object or pending exception is live in the final machine heap.

[ReturnSequences.v](../theories/Palladium/ReturnSequences.v) verifies
a frame that reads an item, clears its list through a callback, and
returns the item. [ReturnExamples.v](../theories/Palladium/ReturnExamples.v)
proves three named programs safe from initialized heaps.

| Initial list at identity 3 | Index | Result | Final list |
| --- | --- | --- | --- |
| `[4, 4]` | 0 | Object 4 | `[]` |
| `[3]` | 0 | Object 3 | `[]` |
| `[4, 4]` | 2 | Pending exception 5 | `[4, 4]` |

The second case removes a self-edge. The receiver and item are aliases
throughout the clear. On a failed read the program skips both the
callback and publication. The success and failure paths have explicit
terminating traces of four steps and one step respectively.
These object-return proofs use semantic typing directly. The executable
refinement checker below covers scalar programs.

## Passing the return value to a second frame

[FrameLink.v](../theories/Palladium/FrameLink.v) composes an object-valued
callee with a fresh scalar caller. One delivery step checks the status,
result channel and exception indicator. On success the caller starts
with the returned object in local 0 and no scalar registers. On error
the entire computation raises and the caller body never executes.

[FrameEmbedding.v](../theories/Palladium/FrameEmbedding.v) lifts each
machine's Iris weakest precondition into this two-frame language.
[FrameTransfer.v](../theories/Palladium/FrameTransfer.v) switches the
active state interpretation at delivery.
[FrameTyping.v](../theories/Palladium/FrameTyping.v) passes the root to
the caller and allows refinements to depend on the identity received.
[FrameSafety.v](../theories/Palladium/FrameSafety.v) proves operational
safety with a final heap and pending indicator. The call site can carry
a linear permission across frames as well as a pure fact.

[FrameSequences.v](../theories/Palladium/FrameSequences.v) and
[FrameExamples.v](../theories/Palladium/FrameExamples.v) verify a
round trip for the list containing itself.

1. The callee takes object 3 from list 3, clears it and returns it.
2. The caller measures the now-empty list, uses the transferred
   permission to append itself again, and measures it a second time.
3. The result is 1, the final list contains its original self-edge,
   and the indicator is clear.

The caller can also inspect a distinct detached object or an exception
object returned as an ordinary value. Re-raising that same exception
bypasses every possible caller body.
[Budget.v](../theories/Palladium/Budget.v) provides a shared proof of
bounded completion for both machines.
[FrameBounds.v](../theories/Palladium/FrameBounds.v) gives the round
trip a budget of ten steps including delivery.

## Capturing a failed call

`TryCall f i yes no` runs the callback using local `i`. A successful
call continues at `yes`. A failure first enters a `Catching` state
with the pending exception set. An explicit capture step transfers the
pending root to object local 0, clears the indicator, and starts `no`.
The two branches therefore see different object stacks.

`RaiseLocal i` checks that the object is a valid exception in the
current world. It moves that occurrence of the local to the pending
slot and releases the other locals. [Pending.v](../theories/Palladium/Pending.v)
proves the transfer using the shared reference and handler-stack rules.
It requires the other runtime resources to be independent of the
pending indicator. The existing handled-exception stack is preserved.
Entering a Python `except` block would also need a handler-stack edit.

[Handling.v](../theories/Palladium/Handling.v) gives rules for callbacks
that preserve the world. [HandlingExamples.v](../theories/Palladium/HandlingExamples.v)
checks a call that may succeed or fail. Its failure branch dereferences
the captured object in a new callback, which requires a clear indicator.
A second example captures the same reserved instance twice and raises
the older local. It retains exactly one pending reference on exit.

## Checking indices

[Scope.v](../theories/Palladium/Scope.v) checks object and scalar
indices using the size of each stack. It traverses both branches and
accounts for the extra object in a failed `TryCall` continuation.
`scope_sound` proves that every reached instruction in accepted code
has its operands. `checked_safety` characterizes what remains to prove
for safety. Every reached instruction needs the right indicator state,
any runtime action needs a possible result, and `RaiseLocal` requires
a valid exception instance.

[ScopeExamples.v](../theories/Palladium/ScopeExamples.v) shows both
limits of the checker. A call to clear a tuple passes the index checks
and gets stuck because the callback requires a list. A payload miss
with an invalid success continuation fails the structural check even
though the Iris proof establishes that this continuation is unreachable.

## Computing a refinement

[Infer.v](../theories/Palladium/Infer.v) lowers a named program, checks
its indices and analyzes the resulting instructions. For example, the
following query uses the definitions from
[InferExamples.v](../theories/Palladium/InferExamples.v).

```coq
Compute (analyze_named TrackUpdates 100%Z ListPayload "x"
  (starting_facts receiver_items) (named_alias TryAppendSelf)).
```

It computes `Some (Report (Some (Interval 3 3)) true)`. Any successful
return is exactly 3 and a resize failure is possible. Consequently
`check_value` rejects an unconditional guarantee of 3. The outer
`None` means the checker could not analyze the program, while
`Report None true` rules out any successful return.

[Analysis.v](../theories/Palladium/Analysis.v) describes one published
sequence, with separate facts for its stored count and effective slot.
Every object local aliases this sequence. Each scalar register has its
own interval. A write through any alias updates the common facts.

| Callback on a two-item sequence | `TrackUpdates` | `ForgetWrites` |
| --- | --- | --- |
| Preserving call | 2 | 2 |
| Append the list to itself | 3 | Bounded result or exception |
| Install an override returning 7 | 7 | Bounded result or exception |
| Arbitrarily change slot dispatch | Bounded result or exception | Bounded result or exception |

The second policy retains facts outside the callback's write footprint.
Both policies preserve scalar snapshots. If a branch condition is
unknown the analysis joins the two possible result intervals.

[AbstractCalls.v](../theories/Palladium/AbstractCalls.v) validates the
callback effects against the machine and the Iris graph.
[InferSound.v](../theories/Palladium/InferSound.v) turns each successful
analysis into a derivation of `typed_regs`.
[InferAdequacy.v](../theories/Palladium/InferAdequacy.v) proves safety
and the inferred result for the named program from a suitable initial
heap. `check_value_sound` gives the exact scalar when the check succeeds.

The checker covers copies, callbacks, scalar measurements and branches,
and length, constant and scalar returns. A reachable item load, handler
or explicit raise still needs a manual proof.
[Unreachable.v](../theories/Palladium/Unreachable.v) permits any
well-scoped continuation after an unconditionally raising call.

## Sharing a local's permission

Each local keeps its own root. [Refinement.v](../theories/Palladium/Refinement.v)
lets a typing proof redistribute the other permissions between aliases.
`typed_consequence` is proved by induction over the typing rules. The
new environment must entail the old evidence in every world and keep
the same object identity at every position. A weaker postcondition must
follow for every result, including exceptions.

[Shares.v](../theories/Palladium/Shares.v) gives a published sequence a
fractional read permission. Each share describes the same payload.
A full write permission excludes any outstanding read share of that
payload. `copy_share` puts half of a local's permission on the copy,
`bind_share` reads using one share, and `combine_shares` returns the
permission to the original. The slot evidence is separate and can be
weakened when the selected method is unknown.

In [ShareExamples.v](../theories/Palladium/ShareExamples.v),
`rejoin_before_append` reads through the copy, rejoins the shares
before mutation and returns the saved length 2 with final payload
`[4, 4, 3]`. A tuple example transfers the entire permission to
the copy and back. Its second read uses the newly installed override
and returns 7.

## Comparing a generated C client

The [C wrapper](../examples/length/length.c) `client_append_length`
passes the receiver twice to `PyList_Append`. If the append succeeds,
it calls `PyObject_Size` on that same receiver. In the named program
above, `f` is `TryAppendSelf`.

[Append.v](../theories/Palladium/Append.v) proves that this callback
and the public array append relation admit exactly the same outcomes
on a published list in a consistent, closed graph. During the call the
runtime holds the one mutable payload permission. Both bindings use
`run_self_append` to recover the current permission and slot fact.
They then use `run_observed_size` from
[SharedLength.v](../theories/Palladium/SharedLength.v) to read the
length. This comparison uses the upper bound of the C binding's
`Py_ssize_t` for both machines.

[AppendExamples.v](../theories/Palladium/AppendExamples.v) proves
safety and exhibits both executions from the same initial list.
[Proof.v](../examples/length/Proof.v) verifies the generated C control
flow. In [Paired.v](../examples/length/Paired.v),
`wp_pair_try_append` matches each completed C call to a named
Palladium execution with the same final world and exception indicator.

| Append result | Final list by identity | Palladium result | C result | Pending |
| --- | --- | --- | --- | --- |
| Success | `[4, 4, 3]` | `Returned 3` | `3` | Clear |
| Resize failure | `[4, 4]` | `Raised 5` | `-1` | Object 5 |

Identity 3 is the list itself. The profile preserves its effective
stored-length slot across append. The separate theorem
`wp_length_paired` starts the C size wrapper at the *post-callback*
world of [ObservedLength.v](../theories/Palladium/ObservedLength.v).
It also covers removal of the slot and an override returning 7.
`wp_pair_generated_box` verifies a generated forwarding function and
the generated `box_length` callback for a receiver known to select
that override.

### Following CPython's actual length dispatch

[PairedDispatch.v](../examples/length/PairedDispatch.v) proves
`routed_size_spec` from the [extracted dispatcher](../implementations/cpython/SizeDispatch.v).
A reversible loan exposes the receiver's type and the method table
entries that justify its effective slot. The proof restores those
resources before calling the slot. `wp_pair_cpython_box` proves the
result 7 through both possible paths. With a present sequence slot
`PyObject_Size` calls it directly. With no sequence length slot it
calls `PyMapping_Size`, which reads the mapping slot.

[PairedStorage.v](../examples/length/PairedStorage.v) connects
the graph to the concrete `ob_size` field. `wp_pair_cpython_stored`
verifies the generated client, dispatcher, [built-in slot](../implementations/cpython/BuiltinLength.v)
and size helpers for a list or tuple. `wp_pair_cpython_append` uses
that implementation for the final length read. It assumes the append
contract, including restoration of the current field and graph. On
resize failure it proves the size field still holds 2.

These comparisons require supplied C function entries, a connection
between the pointer and the logical receiver, and permission to read the
relevant fields. The append example needs two handle permissions for
the same pointer and one payload permission. The examples assume the
corresponding method tables have been set up. Executing a callback
across the two machines would need a separate interoperability proof.

## Machine and proofs

1. [Language.v](../theories/Palladium/Language.v) defines the instructions
   and their transitions independently of the types. A runtime model
   supplies a callback relation and length dispatch through
   [Runtime.Length](../theories/Runtime/Length.v). Every running instruction
   in an ordinary frame requires a clear exception indicator. An uncaught
   error terminates the frame with the corresponding pending exception.
   Missing locals and calls without any possible successor are stuck.
2. [Execution.v](../theories/Palladium/Execution.v) gives the machine an
   Iris state interpretation. One half of a ghost variable belongs to
   the state interpretation and the active interpreter holds the other.
   Agreement identifies the current world. Each step updates the halves
   together. `program_wp` uses the Iris weakest precondition with
   `NotStuck`.
3. [Binding.v](../theories/Palladium/Binding.v) turns an operation into
   an Iris binding. It requires progress and a proof for **every** legal
   successor. `implement_length` produces the existing
   [generic size contract](../theories/Iris/Size.v).
4. [Resources.v](../theories/Palladium/Resources.v) interprets each
   local as an identity with an Iris refinement. A refinement can own
   a linear resource, carry a pure property of the current world, or
   say nothing further. `typed_by_contract` frames local evidence
   across a certified operation. `typed_by_update` lets the callback
   consume that evidence and rebuild it for the successor.
5. [Typing.v](../theories/Palladium/Typing.v) gives syntax-directed
   rules. The call rule checks the same sequence of local identities
   before and after the call. Their refinements may change. The
   `typed_regs_sound` proof derives a WP and releases all local roots on
   both normal and exceptional returns. [Safety.v](../theories/Palladium/Safety.v)
   and [Initialization.v](../theories/Palladium/Initialization.v)
   convert this into operational safety from an initial graph.

[Sequences.v](../theories/Palladium/Sequences.v) provides the example
runtime. [Length.v](../theories/Palladium/Length.v) keeps published
storage and effective slot evidence separate. The proof can read a
stored tuple length only with the appropriate current slot.
[Callbacks.v](../theories/Palladium/Callbacks.v) establishes fresh
post-call evidence. The self-append case uses the existing Iris
`append_list` update and returns the permission for the longer list.

[Bounds.v](../theories/Palladium/Bounds.v) counts instructions along
the longest branch. Every execution prefix consumes at most this
budget. For a program proved adequate with `NotStuck`, every prefix
can reach a permitted result within the remaining budget. The examples
that save and return a measurement each have a budget of five steps.

## Scope

The base machine models one synchronous frame. The composition above
links two frames with a fresh caller and a single object argument.
A callback step summarizes a completed invocation through its relation.
The machine has no Python source parser, callback body interpreter,
thread interleaving within an operation or ABI-specific value layout.
The examples use deferred collection and a single reserved error
object. The instruction bound counts each callback or length action
as a single completed step.
It gives no bound on an implementation's work within that operation.
