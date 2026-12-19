# Palladium

Palladium is a small untyped runtime language for experiments with
ownership and refinement types. Its machine executes operations on object
identities and a runtime world. The proofs use the same Iris object graph,
sequence storage, length and truth contracts as other SnakeEyes bindings.

## Reading guide

| If you want to… | Start here |
| --- | --- |
| Run a complete Rocq example | [A first proof](#a-first-proof) |
| Lower a compositional expression such as `return obj.field` | [Returning an expression](#returning-an-expression) |
| Select a field or global by spelling | [Choosing a name slot](#choosing-a-name-slot) |
| Put `and`, `or` or a conditional inside a call | [Short-circuit expressions](#short-circuit-expressions) and [rebinding during a test](#rebinding-during-a-truth-test) |
| Skip a callback on a known Boolean branch | [Branching on a saved value](#branching-on-a-saved-value) |
| Reuse or discard local slots safely | [When a temporary can be dropped](#when-a-temporary-can-be-dropped) and [the generated C proof](compiled-callbacks.md#reusing-a-slot-while-an-exception-is-active) |
| Lower a nested expression into named temporaries | [Generating a block from an expression](#generating-a-block-from-an-expression) |
| Check a scalar or object argument before a call | [Checking scalar and object operands](#checking-scalar-and-object-operands) |
| Compare `hasattr` and `getattr` when a getter removes itself | [An unread argument keeps a descriptor alive](#when-an-unread-argument-keeps-a-descriptor-alive) |
| Follow roots through `f(obj.field, obj.field)` | [Owning expression results](#owning-expression-results) |
| Retain the first argument while evaluating the second | [An object on the operand stack](#an-object-on-the-operand-stack) and [the generated C execution](compiled-callbacks.md#holding-an-earlier-argument) |
| Keep earlier results live when a later call raises | [Planning calls from a lexical block](#planning-calls-from-a-lexical-block) and [the generated C proof](compiled-callbacks.md#checking-the-source-caller) |
| Run a descriptor getter on the shared call stack | [Calling a descriptor](#calling-a-descriptor) and [reading twice through a suspended caller](#reading-twice-through-a-suspended-caller) |
| Connect compiled code to a runtime call | [Calling an expression frame](#calling-an-expression-frame) and [guarded callbacks](#guarded-callbacks) |
| Connect a frame to the runtime evaluation contracts | [Entering a frame or code object](#entering-a-frame-or-code-object) and [passing keywords](#evaluating-code-with-keyword-arguments) |
| Bind positional defaults and keyword arguments | [Preparing a Python frame](#preparing-a-python-frame) and [changing defaults during a call](#changing-defaults-during-a-call) |
| Inspect two lookups using the generated C Echo | [Palladium calls into generated C](compiled-callbacks.md) |
| Read the active exception through an ordinary callable | [Reading a handler from a frame](#reading-a-handler-from-a-frame), [reading it during cleanup](#reading-the-handler-during-cleanup) and [the nullable C helper](compiled-callbacks.md#returning-an-optional-reference) |
| Replace a Python identity function with a native entry | [Sharing the stack with a native extension](#sharing-the-stack-with-a-native-extension) |
| Supply the first arguments from a constant table | [Supplying captured arguments](#supplying-captured-arguments) |
| Follow a bound method through argument evaluation | [Holding a bound method through a class edit](#holding-a-bound-method-through-a-class-edit) |
| Verify nested calls with duplicate arguments | [Checking a named call](#checking-a-named-call), [global rebinding](#rebinding-a-global-during-argument-evaluation) and [saving a call result](#saving-a-call-result-in-a-local) |
| Retry a call after the callback changes a global | [Native reentry](#changing-a-global-during-native-reentry) and [the one-shot handler](#clearing-an-exception-and-retrying-a-call) |
| Filter a missing attribute after evaluating the default | [Positional getattr](#positional-getattr-on-the-shared-stack) and [the eager default](#when-a-default-can-raise) |
| Check a saved builtin before reading an attribute | [Calling getattr through an alias](#calling-getattr-through-an-alias) and [reusing a proof inside another call](#reusing-a-proof-inside-another-call) |
| Keep global lookup effects while specializing nested calls | [Checking a callable at invocation](#checking-a-callable-at-invocation) and [the recursive condition](#why-recursive-calls-require-two-checks) |
| Return the exception itself through a callback | [Passing a caught exception to a callback](#passing-a-caught-exception-to-a-callback) |
| Compare `with x` to `with x.field` | [Checking the manager expression](#checking-the-manager-expression) |
| See which `x` survives a nested `with` | [Following a rebound local through suppression](#following-a-rebound-local-through-suppression) |
| See which assignment survives a callback failure | [Writing a local inside a handler](#writing-a-local-inside-a-handler) and [the generated C calls](compiled-callbacks.md#reading-a-slot-after-a-callback-fails) |
| Run new calls after catching a failure | [Calling from a bare exception handler](#calling-from-a-bare-exception-handler) |
| Keep, replace or suppress a pending exit during cleanup | [Returning through finally](#returning-through-finally) |
| Re-raise the active exception or request a runtime error | [Bare raise](#bare-raise) |
| Select a handler by evaluating a catch expression | [Checking except clauses](#checking-except-clauses) and [taking the escaping exception](#taking-the-escaping-exception) |
| Call a Python handler while a C caller waits | [Running a statement as a callback](#running-a-statement-as-a-callback) and [the generated relay](compiled-callbacks.md#calling-a-handler-through-relay) |
| Track a saved exit method, suppression and replacement | [Calling a context manager](#calling-a-context-manager) and [changing the exit](#replacing-the-exit-in-a-getter) |
| Reuse a Python proof when a native binding adds state | [Keeping native state private](#keeping-native-state-private) and [partial runtime support](#reusing-a-proof-with-a-partial-runtime) |
| Determine a caller's runtime dependencies | [Choosing which lookups to implement](#choosing-which-lookups-to-implement) and [resolving a name from a callback](#resolving-a-field-name-returned-by-a-callback) |
| Check a recursive Python caller and a native callee | [Recursive calls on the shared stack](#recursive-calls-on-the-shared-stack) |
| Check when a Python call can use a raw size operation | [Specializing a call to len](#specializing-a-call-to-len) and [the scalar and object paths](#the-scalar-and-object-paths) |
| Connect a checked scalar program to the shared size contract | [Implementing a length slot with a block](#implementing-a-length-slot-with-a-block), [generating a scalar method](#generating-a-scalar-length-method) and [replacing a nested body](#replacing-a-nested-body-with-a-length-service) |
| Compare the scalar length instructions | [Saving a scalar across a call](#saving-a-scalar-across-a-call) and [saving and using a length](#saving-and-using-a-length) |
| Read the operational semantics or write an Iris proof | [Machine and proofs](#machine-and-proofs) |
| Follow ownership across a call | [Returning an object](#returning-an-object) and [passing it to a second frame](#passing-the-return-value-to-a-second-frame) |
| Share a tuple between clients | [Two readers of one tuple](#two-readers-of-one-tuple) and [letting an item outlive its tuple](#letting-an-item-outlive-its-tuple) |
| Test an object and refine each branch | [Testing an object](#testing-an-object), [what the checker learns](#what-the-checker-learns) and [CPython’s truth dispatch](#following-cpythons-truth-dispatch) |
| Follow an object returned by `and` or `or` | [Returning an operand](#returning-an-operand), [the caller](#measuring-a-selected-operand), [the C clients](#keeping-the-selected-operand-in-c) |
| Reuse a typing rule for a new operation | [Removing and returning one item](#removing-and-returning-one-item) |
| Track an alias through mutation and failure | [Computing a refinement](#computing-a-refinement) and [retrying an append](#retrying-an-append) |
| Reason about an overridden length method | [Executing a length method](#executing-a-length-method) and [unknown dispatch](#when-the-effective-method-is-unknown) |
| Use the returned object after a list mutation | [Measuring a popped object](#measuring-a-popped-object) and [checking results with post-states](#checking-results-together-with-post-states) |
| Follow a strong reference through C and Palladium | [Returning an owned object from C](#returning-an-owned-object-from-c) and [a checked pop from a physical list](#a-checked-pop-from-a-physical-list) |
| Understand how truth can skip a length callback | [Testing before measuring](#testing-before-measuring) |
| Allow a length method to change its own answer | [A length method that clears its receiver](#a-length-method-that-clears-its-receiver) |
| Connect tuple reads to CPython | [Two owned tuple projections in C](#two-owned-tuple-projections-in-c) |
| Compare a program with generated C | [The shared contract](#comparing-a-generated-c-client) and [CPython’s dispatch](#following-cpythons-actual-length-dispatch) |

## Returning an expression

[Expression.v](../theories/Palladium/Expression.v) gives a single
`Expr.Return` over an untyped expression. For `return obj.field`,
the receiver comes from the local named `obj`. The name comes from
slot 0 of the code object's name table. The compiler produces the
following three operations, followed by the machine's return step.

```coq
From Stdlib Require Import String List.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionLower.
Import ListNotations.
Local Open Scope string_scope.

Example lower_field :
  lower_return (Layout ["obj"] 0 1)
    (Expr.Return (Expr.GetAttr (Expr.Local "obj") (Expr.NameLiteral 0))) =
  Some [ReadLocal 0; LoadNameLiteral 0; LookupAttribute].
Proof. reflexivity. Qed.
```

The layout contains local names, the number of constants and the
number of name literals. [ExpressionLower.v](../theories/Palladium/ExpressionLower.v)
rejects an unknown local or out-of-bounds table index. Python global
names resolve at runtime. `Expr.Global i` first loads a literal
and then performs a lookup in the current world.
`Expr.Call f args` evaluates the callable first, then its arguments
from left to right, then invokes that callable with the resulting
object identities. Loading a name never chooses a builtin by spelling.

The language distinguishes an object identity from a raw scalar.
`Expr.Constant i` reads an object from the constant table, including
when the object happens to be a Python integer. `Expr.Scalar z` and
`Expr.RawLength x` compute internal scalars. Either kind of value can
be returned. `Expr.BoxInteger` invokes the runtime's integer constructor,
which can fail.

[ExpressionEval.v](../theories/Palladium/ExpressionEval.v) specifies
the source operations in order.
[ExpressionMachine.v](../theories/Palladium/ExpressionMachine.v)
executes postfix instructions using a stack of temporaries. Each
successful operation replaces its inputs with its result. An exception
skips the rest of the expression and preserves the world delivered
by the failing operation.

[ExpressionCompiler.v](../theories/Palladium/ExpressionCompiler.v)
proves the translation for an arbitrary initial stack and suffix.
[ExpressionRuns.v](../theories/Palladium/ExpressionRuns.v) connects
it to the operational machine in two ways. `lower_return_possible`
preserves exactly the result and state of each possible terminating
execution. `lower_return_safe` equates universal source safety with
the machine's Iris `NotStuck` adequacy for any postcondition. A
callback with no allowed outcome therefore fails the safety test.

[ExpressionFields.v](../theories/Palladium/ExpressionFields.v) shows
that a literal and a dynamic name held in a local perform the same
lookup when they denote the same object.
[CodeNames.v](../theories/Runtime/CodeNames.v) records its
[Unicode payload](../theories/Runtime/Text.v) separately from
identity. [ExpressionEffects.v](../theories/Palladium/ExpressionEffects.v)
connects the operation to the shared attribute lookup protocol.

In [ExpressionHook.v](../theories/Palladium/ExpressionHook.v), slot 0
holds string object 6 with payload `field`. The receiver's primary
attribute method replaces the class's fallback and raises.
The first read binds the saved descriptor and returns object 6.
A second read sees the replacement and returns receiver 2. In a
separate case the exception does not match `AttributeError`, so
it escapes as object 7 with the class change still visible.
Each example proves safety and supplies an execution witness.

### Choosing a name slot

[SourceExpression.v](../theories/Palladium/SourceExpression.v)
supplies checked constructors for the same expression syntax. The
following example uses the code object's actual name pool and emits
the field program above. It requires no numeric index.

```coq
From Stdlib Require Import String.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Metadata.
From SnakeEyes.Palladium Require Import Expression ExpressionHook SourceExpression.
Local Open Scope string_scope.

Example by_spelling :
  Expr.Return <$> Source.Field field_names (Expr.Local "obj")
    (Metadata.ascii "field") None = Some field_program.
Proof. reflexivity. Qed.
```

The final operand `None` asks for a string identity by spelling.
[SourceSlots.v](../theories/Palladium/SourceSlots.v) proves that
the search succeeds exactly when the spelling is present and all
matching slots denote one object. Repeated slots for the same object
are fine. With two distinct objects bearing the same text, the
caller can pass `Some x` to request the slot for identity `x`.
This matters when an attribute hook returns the name object itself.
The search uses Unicode code points. `Metadata.ascii` just supplies
the sample spelling.

`Source.Global` resolves the **key**. The emitted code still looks
up the callable at runtime. `Source.Constant` selects an existing
object by identity. [SourceExamples.v](../theories/Palladium/SourceExamples.v)
assembles the two [Relay bodies](#changing-a-global-during-native-reentry),
checks missing and ambiguous spellings, and verifies that assembling
`len(switch())` emits a global lookup and calls both objects. See
[the specialization proof](#specializing-a-call-to-len) for the
separate conditions on the captured callable.

### Checking scalar and object operands

A bounded length is a scalar. An object call expects an identity,
even for a Python integer. This frame saves the callable, measures
its argument, boxes the result and invokes the saved callable.

```coq
From Stdlib Require Import String List.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine
  ExpressionFrame SortCheck SortServices.
Import ListNotations.
Local Open Scope string_scope.

Definition checked_example :=
  Body 9 ["f";"x"] (Pools [] [])
    (Expr.Return (Expr.Call (Expr.Local "f")
      [Expr.BoxInteger (Expr.RawLength (Expr.Local "x"))])).

Example checked_call :
  analyze_frame checked_example 2 =
    Some [ReadLocal 0; ReadLocal 1; MeasureLength; MakeInteger; InvokeObject 1].
Proof. reflexivity. Qed.
```

[SortCheck.v](../theories/Palladium/SortCheck.v) checks local and pool
indices and distinguishes these two kinds of operand.
`analyze_return` accepts either kind of result. `analyze_frame`
additionally checks the arity, unique formal names and an object
result. Removing `BoxInteger` here would give a scalar to an object
call. [SortExamples.v](../theories/Palladium/SortExamples.v) checks
that the frame is rejected and that the same `RawLength` on its own
is accepted as a standalone return. Using this operation in place
of a Python call to `len` needs
[separate evidence about the callable](#specializing-a-call-to-len).

[ExpressionSort.v](../theories/Palladium/ExpressionSort.v) proves
that the source check agrees with the
[instruction check](../theories/Palladium/OperandSort.v) on every
successfully lowered expression. The
[operand](../theories/Palladium/SortOperands.v) and
[prefix](../theories/Palladium/SortProgress.v) proofs give valid
indices and the required stack shape at each reachable operation.
A runtime can still lack a service. In `checked_but_blocked`, a global
name loads correctly and the subsequent lookup has no allowed outcome.

[SortServices.v](../theories/Palladium/SortServices.v) identifies
which operations need a runtime proof. On the shared stack the two
sites above are `MeasureLength` and `MakeInteger`. The linker handles
`InvokeObject`. Standalone execution needs a contract for the call too.
Each obligation uses the actual operands and the world after all
earlier successful operations. Exceptions skip the rest.
[SortOperations.v](../theories/Palladium/SortOperations.v) uses
the length and integer contracts to discharge the first two sites.
[SortTyping.v](../theories/Palladium/SortTyping.v) turns the checks
and service proofs into Iris typing. With no extra service sites,
`analyze_frame` accepts exactly the same bodies as the
[call-only check](#checking-a-named-call), by
[`check_frame_analysis`](../theories/Palladium/SortLegacy.v).

[SortProgram.v](../theories/Palladium/SortProgram.v) links this frame
to the abstract native Echo. [SortOutcomes.v](../theories/Palladium/SortOutcomes.v)
proves safety and exhibits a terminating execution. A cache hit
returns integer object 17 with payload 7. A failed measurement raises
object 18. A successful measurement of 300 followed by allocation
failure raises object 19. In `use_every_alias` both locals refer to
object 18, and a failed measurement makes the same identity pending.
The [standalone theorem](../theories/Palladium/SortSafety.v) also
supports returning [the scalar 300](../theories/Palladium/SortScalar.v)
when no constructor is available.

## Owning expression results

Consider a call with two identical argument expressions.

```python
return f(obj.field, obj.field)
```

In [ExpressionHookCall.v](../theories/Palladium/ExpressionHookCall.v),
the first read changes the class. It returns the literal and the
second returns the receiver. The machine passes `[6; 2]` to the
original callable, in that order. The proofs cover a result aliasing
the receiver, an exception from the call, and a failed first argument
that skips both the second read and the call. The descriptor-retirement
proof assumes the caller has no other root to the old descriptor.

| Point in the successful execution | Temporary object identities, top first |
| --- | --- |
| After evaluating the callable | `[5]` |
| After the first read | `[6; 5]` |
| Before invoking the second lookup | `[6; 2; 6; 5]` |
| Just before the call | `[2; 6; 5]` |
| After the call | `[2]` |

[ExpressionOwnership.v](../theories/Palladium/ExpressionOwnership.v)
tracks each occurrence independently. The code table and locals keep
their original roots throughout. Each primitive establishes a root
for its result or pending exception before the machine releases
operands. Errors clear the whole temporary stack. Scalars need no
object root. Root removal is logical. Any finalizer effects must
be covered by the runtime operation that triggers them.

[ExpressionTyping.v](../theories/Palladium/ExpressionTyping.v)
requires a resource proof for the next instruction and checks its
continuation for every possible successor world. The rule `type_known`
specializes the continuation when the result and next world are known.
[ExpressionWP.v](../theories/Palladium/ExpressionWP.v) derives an Iris
weakest precondition with the live frame and an independent result
or exception root. [ExpressionSafety.v](../theories/Palladium/ExpressionSafety.v)
gives operational safety and the actual final heap, pending indicator
and liveness facts. [ExpressionProgress.v](../theories/Palladium/ExpressionProgress.v)
extracts a terminating trace and bounds every execution prefix by
the code length plus one. A callback counts as one abstract effect.
The bound says nothing about how long the callback runs internally.

The attribute example uses [ExpressionGraph.v](../theories/Palladium/ExpressionGraph.v)
to initialize an exclusive graph and reserve runtime roots.
[ExpressionHookOwnership.v](../theories/Palladium/ExpressionHookOwnership.v)
proves the saved descriptor can be retired after the lookup, including
when an exception escapes.
[ExpressionHookSafety.v](../theories/Palladium/ExpressionHookSafety.v)
combines this with the typing rules to prove `return obj.field`
from the initial heap.

For a runtime with hidden storage,
[ExpressionBoundary.v](../theories/Palladium/ExpressionBoundary.v) and
[ExpressionInterop.v](../theories/Palladium/ExpressionInterop.v)
accept shared lookup and positional call contracts at a binding
that establishes progress and covers all permitted transitions.
A proof about a native function still needs an implementation-specific
connection to the binding before it establishes mixed execution.

### Calling a descriptor

A getter can execute Python code, invoke a native function or raise.
To run those calls on the [shared stack](interop.md#the-shared-stack),
reserve an immutable constant for a lookup service. For slot 0,
[DescriptorLower.v](../theories/Palladium/DescriptorLower.v) turns
the field read above into the following sequence.

```text
LoadConstant 0    ReadLocal 0    LoadNameLiteral 0    InvokeObject 2
```

This service is independent of the global named `getattr`. The receiver
and name are expressions that can both run callbacks. The service
consults the resulting world, even if evaluating the name changed the
receiver's class. [DescriptorCheck.v](../theories/Palladium/DescriptorCheck.v)
proves that reserving an in-range slot preserves the index checks and
the scalar and object sorts. [DescriptorFlow.v](../theories/Palladium/DescriptorFlow.v)
proves preservation of possible results and the stronger progress and
all-results interpretation for a routine with locals and branches.

[DescriptorPlan.v](../theories/Palladium/DescriptorPlan.v) specializes
[generic_get](../theories/Runtime/Attributes.v) to plain names, reserved
errors for invalid inputs and missing fields, and callable getters.
The runtime chooses a directly readable value, an error, or a request
for `getter(descriptor, receiver, owner)`. The getter receives the
receiver's dynamic class. [DescriptorRuns.v](../theories/Palladium/DescriptorRuns.v)
relates completed calls of the lowered frame to the source read with
that same stack for nested calls. The theorem requires evidence that
the service is selected for every relevant pair of arguments.

[DescriptorGraph.v](../theories/Palladium/DescriptorGraph.v) and
[TailGraph.v](../theories/Palladium/TailGraph.v) derive an open Iris
body rule. The callable and each argument receive their own root, even
if two positions alias. A getter can remove the descriptor from its
class while it is active. On resumption the service releases its loans
in the updated world. [DescriptorContract.v](../theories/Palladium/DescriptorContract.v)
packages the result as `item_call_spec`, preserving both inputs and
an independent success root or the pending exception. `read_view`
derives the weaker shared identity observation `read_spec` when
the client only needs to observe which object was returned.

#### A getter that removes its own class entry

[GetterProgram.v](../theories/Palladium/GetterProgram.v) runs these
Palladium frame bodies on the shared stack.

```python
def reader(obj):
    return obj.field

def twice(obj):
    saved = obj.field
    return obj.field

def getter(descriptor, obj, owner):
    return target(descriptor)
```

[GetterHeap.v](../theories/Palladium/GetterHeap.v) starts with an
instance value 13 shadowed by data descriptor 14. Both `__get__`
and `__set__` come from the descriptor's type. The getter looks up
`target` first in globals and then in a custom builtins mapping.
[GetterModel.v](../theories/Palladium/GetterModel.v) specifies the
mapping read as one abstract effect. It replaces the class attribute
with plain value 11 before returning the native Echo callable or
raising exception 7. The first read succeeds with descriptor 14
because Echo receives the original object. A later read returns
the now-visible instance value 13.

[GetterOutcome.v](../theories/Palladium/GetterOutcome.v) proves the
exact results, the class change on either exit and agreement with
a wrapper that accepts the name as a second argument. Passing the
receiver itself for the name raises the invalid-name error, while
a valid absent name raises a different error. [GetterLink.v](../theories/Palladium/GetterLink.v)
gives the same owned read contract to the service and wrapper.

[GetterSafety.v](../theories/Palladium/GetterSafety.v) proves safety
and a terminating execution from the checked heap. Consider a sweep
after returning, with just the callable, receiver and result or
pending exception as roots. The old descriptor survives exactly
on a single successful read of the installed descriptor. The second
read releases the saved local on return. An error skips it entirely.
The sweep is a property of the final graph. This proof uses the
abstract native Echo participant.

#### An object on the operand stack

Consider an ordinary call with two evaluated arguments.

```python
def sample(pick, obj, use):
    return pick(obj.field, use(obj.field))
```

In [OperandProgram.v](../theories/Palladium/OperandProgram.v),
`pick` is callable 22. Initially it would return the right argument.
The first field read uses the getter above. Its class edit also
switches 22 to a Python frame that returns the left argument.
The world models the active implementation through a registry.
Both code objects are available. No concrete function layout or
implementation of code replacement is assumed.

1. Load 22 and keep it on the stack.
2. Read `obj.field`. The getter unlinks descriptor 14 and returns
   it through Echo. No heap edge now points to 14.
3. Read `obj.field` again and call `use` on the instance value 13.
   The caller suspends with 14 and 22 still on its operand stack.
4. If `use` is Echo, dispatch 22 on `[14, 13]` in the **changed**
   world. The result is 14. If `use` raises, `pick` never runs.

[ArgumentPath.v](../theories/Palladium/ArgumentPath.v) sequences
arbitrary argument effects left to right, including nested calls.
Under universal observations it requires progress after every
reachable successful operand.
[OperandPath.v](../theories/Palladium/OperandPath.v) specializes
this rule. [OperandOutcome.v](../theories/Palladium/OperandOutcome.v)
relates the two source `GetAttr` operations to the descriptor
service and proves that selecting the implementation early would
give the wrong answer.

[StackPrefix.v](../theories/Palladium/StackPrefix.v) and
[SegmentPrefix.v](../theories/Palladium/SegmentPrefix.v) let a proof
stop inside a call, even when no final result is known.
[OperandPrefix.v](../theories/Palladium/OperandPrefix.v) reaches the
dispatch of `use`. [SuspendedCall.v](../theories/Palladium/SuspendedCall.v)
splits the input loans from the suspended caller. Every held
occurrence survives a sweep of the updated heap on return, including
when an exception is pending.

[OperandTyping.v](../theories/Palladium/OperandTyping.v) links
the Python frames to the shared contracts.
[OperandSafety.v](../theories/Palladium/OperandSafety.v) proves
that removing just the first argument from that suspended frame
would make 14 collectible. At the outer return, the result alone
keeps 14 alive on success. On failure a sweep with the remaining
caller and pending roots can collect it.
[The generated C example](compiled-callbacks.md#holding-an-earlier-argument)
checks the intermediate control point and the final answer with
native callbacks. [Dropping the result](#a-getter-changes-the-next-call)
tests the consequence of releasing this reference too early.

#### Capturing a fallback

[FallbackControl.v](../theories/Palladium/FallbackControl.v)
saves a primary callable and an optional second callable. On a
matching error it clears the pending exception and passes the same
argument identities to the saved function in the resulting world.
A successful primary call, a nonmatching error or an absent fallback
skips the clear. The second call's outcome is final, even if it raises
the same exception. [FallbackRuns.v](../theories/Palladium/FallbackRuns.v)
proves this operational correspondence. `filter_fallback` relates it
to the shared runtime exception filter.

[FallbackWP.v](../theories/Palladium/FallbackWP.v) and
[FallbackGraph.v](../theories/Palladium/FallbackGraph.v) preserve
the selected functions and argument roots across both calls. The
clear step uses `supports_release`, allowing any permitted cleanup
effect that restores the runtime with an empty pending indicator.
[FallbackHooks.v](../theories/Palladium/FallbackHooks.v) proves the
specialization to [AttributeHook.v](../theories/Runtime/AttributeHook.v)
for ordinary function descriptors. This profile assumes unobservable
temporary drops and requires a live receiver when binding the saved
fallback. [FallbackContract.v](../theories/Palladium/FallbackContract.v)
installs the shared strong lookup contract for a selected family of
receivers while retaining another implementation for other types.

#### Replacing the saved `__getattr__`

[HookStackProgram.v](../theories/Palladium/HookStackProgram.v) reuses
the reader and getter above. The class of object 2 also supplies an
ordinary `__getattribute__` that performs generic lookup and an
initial `__getattr__` that calls Echo on the name. Both the getter’s
class edit and the cleanup of a matching exception install a new
fallback. The new function performs a base lookup of the absent
name `target`. It bypasses custom hooks, so the example never needs
a bound on recursive fallback calls.

| Starting with the original fallback | Outcome | Exceptions cleared |
| --- | --- | --- |
| The getter raises an exception classified as `AttributeError` | The saved fallback returns the string object `field` (6) | 1 |
| The same read followed by a second read | The second read returns the instance value (13) | 1 |
| The getter raises an unrelated exception | Exception 7 escapes after the class edit | 0 |
| Read missing `target` twice through the dynamic wrapper | First the name (12), then exception 15 from the replacement | 1 per read |
| Pass the receiver as the name too | Invalid-name exception 31 | 0 |

[HookStackLookup.v](../theories/Palladium/HookStackLookup.v) proves
agreement of the literal and dynamic reads for every receiver, including
those without the hook. [HookStackOutcome.v](../theories/Palladium/HookStackOutcome.v)
derives the table from actual stack requests using an abstract native
Echo. Class writes during name resolution and cleanup are atomic
effects here. [HookStackTyping.v](../theories/Palladium/HookStackTyping.v)
justifies both with graph updates. Clearing consumes exactly the
pending root. The suspended frame still owns the original fallback.

[HookStackLink.v](../theories/Palladium/HookStackLink.v) derives the
shared strong lookup spec. [HookClient.v](../theories/Palladium/HookClient.v)
then uses only the owned public contract. It passes the first result
back as the next name. The [client binding](../theories/Palladium/UseResult.v)
returns the saved result even on a second-call error. For the missing
name, it finishes with two independent references to object 12 and
pending exception 15. An error on the first read skips the second.
This is a composition of binding contracts, separate from the
`twice` frame that releases its saved local on return.

[HookStackSafety.v](../theories/Palladium/HookStackSafety.v)
proves safety and gives a terminating execution for each read. A
sweep of the final graph can retain the removed callable or descriptor
only if it is still rooted. [RootOnly.v](../theories/Palladium/RootOnly.v)
checks this criterion for any object with no incoming edges from
other objects, including one that directly references itself.

#### Passing a result into the next call

An owned result can be live and still be an invalid key. Consider
this client with a two-argument lookup service `read`.

```text
saved = read(obj, name)
next = read(obj, saved)
```

The client keeps `saved` across the second call and hands it back
on either exit. A first-call error leaves no saved value. In the
getter example, the input name `field` leads to three cases.

| First lookup | Saved identity | Second lookup |
| --- | --- | --- |
| Getter returns the descriptor | 14 | Invalid name, pending error 31 |
| Getter raises a matched error and the fallback echoes the name | 6 | Instance value 13 |
| Getter raises an unmatched error | None | Skipped, pending error 7 |

[SequentialFollow.v](../theories/Palladium/SequentialFollow.v)
joins two machines that share a state. The first result either
finishes the client or supplies input to the next machine.
[FollowBinding.v](../theories/Palladium/FollowBinding.v) proves
the WP rule and exact trace costs. [DispatchFollow.v](../theories/Palladium/DispatchFollow.v)
applies them to two successive calls on the mixed stack.
`use_exact` characterizes every completed execution in both directions.
The second invocation starts in the first one's final world, including
its private resources. There is no new graph or implicit cleanup.
[FollowGraph.v](../theories/Palladium/FollowGraph.v) proves safety
from an initialized heap and preserves the saved root independently
of the result or pending error.

[HookFollowClient.v](../theories/Palladium/HookFollowClient.v)
proves the client WP using only the public lookup contract, with a
rule for instantiating it under a private implementation.
[HookFollow.v](../theories/Palladium/HookFollow.v) supplies the
exact results and terminating witnesses.
[HookFollowSafety.v](../theories/Palladium/HookFollowSafety.v)
shows why the extra root matters. After the invalid-name exception,
a sweep retains descriptor 14 through the saved identity alone.
Removing that root makes the descriptor collectible while the
same error remains pending.

[HookSequence.v](../examples/c_functions/HookSequence.v) runs both
lookups with the generated C Echo. The [outcome table](compiled-callbacks.md#two-lookups-one-native-history)
tracks the saved value and exception alongside the exact C increment log.

## Calling an expression frame

```python
def echo(x):
    return x
```

[Runtime/Interop.v](../theories/Runtime/Interop.v) describes calls by
the evaluated callable identity, argument list and world. The
[Iris contract](../theories/Iris/Interop.v) borrows the callable and
arguments. In this example the caller recovers each loan and gains
a separate owned reference to `x`. This also works for `echo(echo)`.

[ExpressionFrame.v](../theories/Palladium/ExpressionFrame.v) describes
a code object by its identity, positional parameters, literal pools
and statement. The checked entry rejects duplicate parameters and
requires exactly as many positional arguments as parameters. The
same object can occur at several positions.
[ExpressionDispatch.v](../theories/Palladium/ExpressionDispatch.v)
can route unsupported calls to the runtime's fallback. The fallback
defines whether a call raises an arity error or uses another convention.

[ExpressionEntry.v](../theories/Palladium/ExpressionEntry.v)
runs the compiled instructions under their Iris weakest precondition.
The Python frame boundary accepts an object or a pending exception.
A scalar result needs explicit boxing to cross it.
[ExpressionFrameRoots.v](../theories/Palladium/ExpressionFrameRoots.v)
keeps the code identity and literal tables alive for the duration
of the call, then releases those roots on either exit.

[ExpressionBody.v](../theories/Palladium/ExpressionBody.v) offers
three ways to establish the shared `body_spec`.

| Rule | Evidence supplied by the frame implementation |
| --- | --- |
| `frame_body_spec` | Checked lowering, liveness and semantic typing for the selected inputs |
| `frame_body_from_runtime` | The same facts derived by inspecting the current runtime and argument loans |
| `frame_body_wp` | A proof of the body's weakest precondition using resources available at the call |

[ExpressionRefinement.v](../theories/Palladium/ExpressionRefinement.v)
lets a postcondition use the actual execution trace. A proof against
an abstract specification can thus also establish the body's
concrete expression transition relation.
[ExpressionIdentity.v](../theories/Palladium/ExpressionIdentity.v)
proves that the compiled `echo` and the abstract native Echo have the
same returned identity and world on unary calls. The theorem
`run_identity_frame` exposes the three references separately.
A [generated C implementation](../examples/c_functions/Proof.v)
can be verified against the shared protocol on its own.

### Preparing a Python frame

The [entry adapter](../theories/Palladium/ParameterCall.v) accepts
evaluated operands in [vector argument order](../theories/Runtime/VectorArguments.v)
and [parameter records](../theories/Runtime/Evaluation.v). It checks
a fixed positional signature before handing control to the same
positional frame. The caller supplies evidence about the actual
callee's signature and default identities at entry. This matters if
the evaluation of an argument changed the callee's defaults.

For example, consider `f(first, /, second=b, third=c)`. The
[checked examples](../theories/Palladium/ParameterFrames.v) show
the following assignments. The letters denote object identities.

| Already evaluated call | Local slots in declaration order | Unused default references |
| --- | --- | --- |
| `f(a, third=z, second=y)` | `a, y, z` | `b, c` |
| `f(a, third=b)` | `a, b, b` | `c` |
| `f(first=a)` | Rejected because `first` is positional-only | Both remain with the caller |

[ParameterSlots.v](../theories/Palladium/ParameterSlots.v) proves
the executable assignment equivalent to rules for positional,
keyword and default values. The [plan](../theories/Palladium/ParameterPlan.v)
rejects extra or missing arguments and repeated keyword spellings.
Equal string payloads count as a duplicate even if their identities
differ. This profile requires exact strings with known payloads,
no keyword-only or variadic parameters and no closure cells.

[ParameterOwnership.v](../theories/Palladium/ParameterOwnership.v)
uses a permutation of references to lend exactly the ordered values
to the call. The names and unused defaults stay rooted throughout.
The proof returns every loan and any independently owned result,
including when a key, a value and the result all alias.
[ParameterStack.v](../theories/Palladium/ParameterStack.v) proves
safety and describes the exact terminating executions. Rejection
bypasses the function body. The [example reporting service](../theories/Palladium/ParameterReport.v)
sets a reserved exception, while the general rule permits a world
change during reporting.

[RelayParameters.v](../theories/Palladium/RelayParameters.v) runs
`def outer(trigger=thunk): return target(trigger)`. It checks that
the exposed spelling `trigger` lowers to the same positional code
as the internal name `thunk`. The [safety proof](../theories/Palladium/RelayParameterSafety.v)
covers omission, positional passing, named passing, a key passed as
its own value, and three rejected inputs. In `error_order` a repeated
key leaves `target` unchanged. A valid named call reaches the
descriptor and installs Echo before raising the very same exception.
The adapter starts after expression evaluation. The duplicate-key
test constructs a runtime argument vector directly.

### Changing defaults during a call

When should `choose` read its defaults in this expression?

```python
old_value = "trigger"

def caller(choose):
    return choose(target=receiver.trigger)

def choose(target, trigger=old_value):
    return target.trigger(trigger)

def echo(x):
    return x
```

The first property access changes `choose.__defaults__` from
`("trigger",)` to `("target",)` and returns the receiver. Argument
binding then assigns `"target"` to the local named `trigger`.
The second access, inside `choose`, changes the defaults back and
returns `echo`. That assignment to the function leaves the existing
local intact. The result is the **same string object** that was in
the intermediate tuple.

The following property and assertions check all three outcomes on
CPython 3.13.15. Run the function definitions above first.

```python
old = choose.__defaults__
new = ("target",)
error = ValueError("getter")

class Receiver:
    @property
    def trigger(self):
        changed = choose.__defaults__ is new
        choose.__defaults__ = old if changed else new
        if failure is changed:
            raise error
        return echo if changed else self

receiver = Receiver()
for failure in (None, False, True):
    choose.__defaults__ = old
    try:
        value = caller(choose)
    except ValueError as caught:
        assert failure is not None and caught is error
    else:
        assert failure is None and value is new[0]
    assert choose.__defaults__ is (new if failure is False else old)
```

The property body is a specification of a descriptor effect in
[DefaultModel.v](../theories/Palladium/DefaultModel.v). The
proof checks the descriptor route and the actual graph edge to
the defaults tuple. The three function bodies are untyped Palladium
expressions in [DefaultProgram.v](../theories/Palladium/DefaultProgram.v).
The snippet gives a behavior check. The formal theorems start from
those expressions and the specified getter.

| Failure point | Returned or pending identity | Function's final defaults tuple |
| --- | --- | --- |
| Neither access | Returns object 12, also the keyword name | Original tuple 15 |
| First access | Exception 7, before assignment | New tuple 16 |
| Second access | Exception 7, after assignment | Original tuple 15 |

[KeywordExpression.v](../theories/Palladium/KeywordExpression.v)
lowers a call with positional values and explicit keyword pairs to
an ordinary `Expr.Call`. It checks the adapter constant and name
slots and rejects duplicate spellings. The [evaluation proof](../theories/Palladium/ArgumentSequence.v)
keeps the callable first, then positional expressions, then keyword
expressions, stopping at the first exception. The hidden adapter
comes from the rooted constant pool. Its behavior requires a
registration proof. [KeywordPack.v](../theories/Palladium/KeywordPack.v)
proves that unpacking its object operands recovers the exact
callable, positional values and keyword pairs.

[KeywordDynamic.v](../theories/Palladium/KeywordDynamic.v) reads
the signature and default identities in the invocation world. The
specialized path requires exact string keys and a known signature
in the [supported fragment](#preparing-a-python-frame). It delegates
other cases to the supplied fallback. [KeywordLoans.v](../theories/Palladium/KeywordLoans.v)
keeps the old defaults alive through arbitrary calls and allows
reentrant release. [KeywordEntry.v](../theories/Palladium/KeywordEntry.v)
gives a common contract for a direct service and a registered
participant holding an additional adapter reference.

The [adapter participant](../theories/Palladium/KeywordNative.v)
implements a specific profile. Unsupported calls raise a reserved
exception and release defers collection. It requests execution on
the same mixed stack and forwards the actual reply. The
[execution proof](../theories/Palladium/KeywordNativeRuns.v)
connects those steps to the service. The [loan proof](../theories/Palladium/KeywordGraph.v)
restores the original vector without rereading the declaration.
[KeywordStackWP.v](../theories/Palladium/KeywordStackWP.v) links
the adapter to open bodies. [KeywordLowered.v](../theories/Palladium/KeywordLowered.v)
retains the contract when the Python bodies are normalized into
named temporaries.

[DefaultResults.v](../theories/Palladium/DefaultResults.v) proves
the results in the table using the lowering equivalence.
[DefaultTyping.v](../theories/Palladium/DefaultTyping.v) supplies the
ownership argument for each frame. [DefaultSafety.v](../theories/Palladium/DefaultSafety.v)
proves safe normalized executions, witnesses all three outcomes and
excludes returning the stale object 13. The adapter here is abstract.
It has no C calling convention or dependency on a particular
interpreter's memory layout.

### Sharing the stack with a native extension

Keep `caller`, `choose` and the adapter above, and let function 5
run the native Echo entry. Its argument may still be a default that
was removed from the function while evaluating the call. Echo must
return an independent root for that same identity.

[DefaultMembers.v](../theories/Palladium/DefaultMembers.v) installs
the replacement. The successful path now has these calls.

```text
caller(choose)
  → keyword adapter(choose, receiver, target name)
    → choose(receiver, new_value)
      → Echo(new_value)
```

The first descriptor access precedes the adapter. The second runs
inside `choose`, before Echo. An exception in either access bypasses
Echo, leaving a different tuple in the function's defaults field.
The [safety proof](../theories/Palladium/DefaultMemberSafety.v)
reuses the original keyword contract, including those effects.
`extension_defaults_safe` proves safety from the same initial roots.
`extension_defaults_exact` also witnesses every expected outcome.
Echo here runs in the abstract [shared stack](interop.md#the-shared-stack).
The proof stays independent of the representation of a native frame.

[DefaultVerification.v](../examples/c_functions/DefaultVerification.v)
installs the generated C Echo body for this same program and
tracks the retained identity in a private increment log. The
[compiled callback guide](compiled-callbacks.md) explains the
imports, memory guarantees and examples with nested reentry.

The general argument separates three obligations.

1. [ParticipantSum.v](../theories/Palladium/ParticipantSum.v) groups
   participants. A code or saved continuation carries its member's
   tag through every suspension. [MemberRuns.v](../theories/Palladium/MemberRuns.v)
   and [MemberWP.v](../theories/Palladium/MemberWP.v) relate member
   steps to the host stack. The grouping works on either side.
2. [ServiceRegistration.v](../theories/Palladium/ServiceRegistration.v)
   chooses a replacement from the resolved frame. A global or
   attribute with the same spelling may resolve elsewhere.
   Prove local equivalence for each replacement and for fallback
   under an arbitrary interpretation of subcalls.
   `registered_calls` then proves equality of completed calls at all
   nesting depths. Divergence and stuckness would both have no
   completed call, so this argument alone cannot establish safety.
3. [MemberReadiness.v](../theories/Palladium/MemberReadiness.v)
   reuses frame proofs in the new registry. It also supports bindings
   with a private state. [MemberLink.v](../theories/Palladium/MemberLink.v)
   combines the [frame](../theories/Palladium/FrameMemberWP.v)
   and [adapter](../theories/Palladium/KeywordMemberWP.v) ownership
   proofs under the common call contract. The native backend still
   has to prove the steps of its own entries, including fallback.

#### Keeping implementation state private

A binding can give Echo additional private state, such as an
increment history or space for native frames. The expression proof
still observes the same callable, arguments and public graph.
[MemberInvocation.v](../theories/Palladium/MemberInvocation.v)
summarizes a tail call up to dispatch. [DefaultPath.v](../theories/Palladium/DefaultPath.v)
uses the rule to show exactly when the changing-defaults example
reaches `Echo(12)`. It leaves every result and state change inside
Echo to its binding. On an exception during the first read, the
rule needs no facts about the second read or the keyword adapter.

To extend such a host, prove three facts.

* Show that ordinary host instructions leave private state alone.
  [ParticipantExtension.v](../theories/Palladium/ParticipantExtension.v)
  composes this property across members and layers of state.
  [KeywordExtension.v](../theories/Palladium/KeywordExtension.v)
  lifts the string model and proves that argument assignment reads
  the same keys and defaults. Requests may change the private state
  before their saved continuations resume.
* Relate each native entry and its fallback to the public call
  semantics, assuming the relation for their own nested calls.
  [ParticipantProjection.v](../theories/Palladium/ParticipantProjection.v)
  lifts this proof through every completed execution.
  [MemberProjection.v](../theories/Palladium/MemberProjection.v)
  reuses the original Iris readiness proofs. At entry, the binding's
  private resource must establish validity of the current state.
  The backend still owes the operational proofs for its methods.
* When concrete witnesses matter, prove the converse for a native
  invocation with enough private space.
  [ParticipantRealization.v](../theories/Palladium/ParticipantRealization.v)
  lifts that proof by induction on a completed public execution.
  Sequential calls can reuse space when the binding proves that
  capacity is restored. The native rule must account for any frame
  still suspended across a subcall. The resulting bound can depend
  on the execution. It does not imply termination or a uniform bound
  for every call of a recursive program.

Once the binding has proved its own call contract, it can hide
its private resources from the client. [PublicBinding.v](../theories/Palladium/PublicBinding.v)
packages the actual world and its validity proof inside the runtime
predicate. `project_call_spec` uses the projection of completed calls
to give that same entry the public contract. Inputs, result ownership
and the pending exception are unchanged. The existential package
carries the binding's resources from one operation to the next.
`public_layers` lets a binding hide several layers in either one
step or successive steps.

For instance, [HookStackContract.v](../theories/Palladium/HookStackContract.v)
derives the owned lookup contract for both the service and the
[dynamic wrapper](#replacing-the-saved-__getattr__). A client can
use `projected_query` with any binding that proves this projection,
even one with other kinds of native entries. This result still
requires the implementation's Iris call proof. Relating completed
executions alone cannot rule out stuck states.

### Entering a frame or code object

Two runtime operations can reach the same Python body.
`PyEval_EvalFrame` needs permission to enter an existing activation.
`PyEval_EvalCode` first resolves builtins, constructs a temporary
function and prepares a new activation. The
[shared semantics](../theories/Runtime/Evaluation.v) and
[Iris contracts](../theories/Iris/Evaluation.v) describe both.
[EvaluationEntry.v](../theories/Palladium/EvaluationEntry.v) relates
ordinary dispatch to execution of an expression frame with calls
on the same mixed stack. The entry proof identifies the body,
callable and assigned positional values in the current world.

* [EvaluationFrame.v](../theories/Palladium/EvaluationFrame.v)
  implements `frame_spec` from a frame reader, the linked call
  contract and a way to publish an owned result. The reader opens
  only an authorized frame. It gets all its loans back on either exit.
* [EvaluationSetup.v](../theories/Palladium/EvaluationSetup.v)
  shows where the temporary function has to be released. A failed
  preparation releases it immediately with the error pending.
  After successful preparation, release waits until the frame has
  returned or raised.
* [EvaluationCode.v](../theories/Palladium/EvaluationCode.v)
  proves `eval_spec` by composing those steps. A release can reenter
  and change the world. [EvaluationWP.v](../theories/Palladium/EvaluationWP.v)
  additionally connects the contract to execution when successful
  setup and cleanup can be performed by logical updates alone.

The [example evaluator](../theories/Palladium/ThunkEvaluation.v)
uses the [descriptor thunk](#changing-a-global-during-native-reentry).
It resolves builtins in namespace 11, lends registered function 3
for code 4, and enters with no positional arguments. The descriptor
installs Echo before returning receiver 2 or raising 7.
[ThunkBindings.v](../theories/Palladium/ThunkBindings.v) implements
the loans by acquiring and releasing actual roots in the Iris model.

The [operational proofs](../theories/Palladium/ThunkSafety.v) protect
frame handle 6 and its callable on the frame path, or code 4 and
namespace 11 on the code path. This example ties frame permission
to the initial namespace state. After the edit the handle is still
live, but no longer authorizes entry. The code execution theorem
assumes release of the temporary preserves the world. These are
assumptions of the example runtime. The verified [C clients](../examples/evaluation/Proof.v)
use the same evaluation contracts with their own ABI bindings.
Linking those clients to this interpreter would also require
a concrete representation and execution bridge.

### Evaluating code with keyword arguments

The extended evaluation entry adds three lifetimes to the temporary
function. It always makes a tuple of defaults. With keywords it also
needs a tuple of names and storage for a vector of values. For
`PyEval_EvalCodeEx` the [runtime relation](../theories/Runtime/Evaluation.v)
allows **a null result with no pending exception** when reservation
of that vector fails. A raised exception and this failure can have
the same result handle. Callers must retain the indicator in the
postcondition. Without keywords the reservation is skipped.

[EvaluationLease.v](../theories/Palladium/EvaluationLease.v) defers
release only when setup produces a usable value. The
[vector proof](../theories/Palladium/EvaluationVector.v) accounts
for storage only after a successful reservation.
[EvaluationExtended.v](../theories/Palladium/EvaluationExtended.v)
proves the resulting split into setup, frame execution and teardown
equivalent to the runtime operation. On return or exception the
temporary function is released first, then the names tuple, then
the vector is freed, then the defaults are released. On failed
reservation only the two tuples need cleanup.
[EvaluationOperands.v](../theories/Palladium/EvaluationOperands.v)
implements the shared `extended_spec` with independent function
and storage permissions. [EvaluationOperandWP.v](../theories/Palladium/EvaluationOperandWP.v)
adds an operational proof when the preparation and teardown
services can be realized by logical updates.

The [example](../theories/Palladium/OuterEvaluation.v) evaluates
code for `def outer(trigger=target_name): return target(trigger)`.
The default is the string object `"target"` (12). The keyword
`trigger` (13) can supply the descriptor thunk (3) instead.
The example can lend the existing immutable tuples 16 and 15
with exactly the required contents. It models vector capacity
explicitly and defers finalization on release of both tuples and
the temporary function. These choices describe a logical runtime.

| Argument and target at entry | Result | Target at exit |
| --- | --- | --- |
| Thunk, Relay, successful descriptor | Receiver 2 | Echo |
| Thunk, Relay, raising descriptor | Exception 7 | Echo |
| Default string, Relay | Exception 7, string cannot be called | Relay |
| Either argument, Echo | A fresh reference to the input identity | Echo |
| Thunk, no vector space | No object and no pending exception | Unchanged |

[EvaluationTrace.v](../theories/Palladium/EvaluationTrace.v)
and [OuterEvaluationTrace.v](../theories/Palladium/OuterEvaluationTrace.v)
derive the results in the table. [OuterBindings.v](../theories/Palladium/OuterBindings.v)
protects the temporary loans separately from the caller's roots.
[OuterSafety.v](../theories/Palladium/OuterSafety.v) proves exact
terminating runs and safety of the mixed stack after setup, including
liveness of the input references after the namespace changes.
If reservation fails, the caller recovers its loans without entering
the stack. The native participants in this example are abstract.

## Checking a named call

For `return f(x, g(x), x)`, the caller has already loaded `f` and
the first `x` when `g(x)` runs. The following check works even if
all three local names denote the same object.

```coq
From Stdlib Require Import String.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameChecked.

Local Open Scope string_scope.

Definition combine :=
  Body 20 ["f"; "g"; "x"] (Pools [] [])
    (Expr.Return (Expr.Call (Expr.Local "f")
      [Expr.Local "x"; Expr.Call (Expr.Local "g") [Expr.Local "x"]; Expr.Local "x"])).

Example three_parameters : check_frame combine 3 = true.
Proof. reflexivity. Qed.

Example missing_argument : check_frame combine 2 = false.
Proof. reflexivity. Qed.
```

[FrameChecked.v](../theories/Palladium/FrameChecked.v) checks
arity, distinct parameters and lowering. Its
[expression check](../theories/Palladium/FrameCheck.v) accepts
locals, constants, name literals and positional calls nested to
arbitrary depth. Given the live code and pool identities,
`checked_on_stack` proves readiness of that Python frame in a mixed
program. The linker still needs proofs for the selected callees.
A successful check allows mutation, exception and divergence.
[FramePositional.v](../theories/Palladium/FramePositional.v)
also proves the exact call effect for any reordering of locals and
for repeating one argument any number of times.

A rejected expression may need a proof about a runtime operation.
[FrameExpression.v](../theories/Palladium/FrameExpression.v) tracks
the saved operands and separate success and exception continuations.
[FrameArguments.v](../theories/Palladium/FrameArguments.v)
evaluates arguments left to right. [FrameOperations.v](../theories/Palladium/FrameOperations.v)
covers global resolution, attribute lookup, raw length and boxing.
[FrameResults.v](../theories/Palladium/FrameResults.v) connects
these source proofs to the runtime's actual frame executions.

### Rebinding a global during argument evaluation

```python
def outer(switch, x, y):
    return target(x, switch(x), target(y), x)

def switch(x):
    return x.trigger

def pick(a, b, c, d):
    return c
```

In the [model](../theories/Palladium/SavedGlobalModel.v), the
descriptor for `trigger` replaces the global `target` with unary
Echo. It then returns `x` or raises. Both lookups of `target` use
the same rooted string, object 12, which also serves as `y`.

| Entry and getter behavior | Observed exit | Stack steps |
| --- | --- | --- |
| `target` is `pick`, getter returns | Echo returns 12, then the saved `pick(2, 2, 12, 2)` returns 12 | 31 |
| `target` is `pick`, getter raises | Exception 7 propagates before the second lookup | 15 |
| `target` is already Echo | Echo accepts one argument but the outer call passes four, raising 7 | 28 |

Every exit leaves Echo installed.
[SavedGlobalTyping.v](../theories/Palladium/SavedGlobalTyping.v)
uses the checker for `pick` and source rules for the two dynamic
[frames](../theories/Palladium/SavedGlobalProgram.v). The
[descriptor proof](../theories/Palladium/SavedGlobalSupport.v)
updates the graph with all callers' roots in place.
[SavedGlobalSteps.v](../theories/Palladium/SavedGlobalSteps.v)
exposes the suspended stack at each request.
[SavedGlobalRuns.v](../theories/Palladium/SavedGlobalRuns.v) combines
those forced traces with [graph safety](../theories/Palladium/SavedGlobalSafety.v)
to prove exact results, pending state and liveness.

Once the binding changes, no heap edge points to the saved picker.
[SavedGlobalSweep.v](../theories/Palladium/SavedGlobalSweep.v)
proves that its captured root suffices to survive a collection.
Without it, a sweep retires the picker if no other root holds it.
This is a separate collection proof. The step counts above omit
collection and describe the abstract shared stack.

### Saving a call result in a local

```python
def outer(switch, x, y):
    saved = target
    value = switch(x)
    return saved(value, value, target(y), value)
```

The [block](../theories/Palladium/BlockCapture.v) evaluates
`switch(x)` once and uses its result three times. In the model
above, every successful switch returns `x`. That fact justifies
using `value` in all three positions. The two programs have the
[same return, exception and final world](../theories/Palladium/BlockCaptureRuns.v)
in every modeled starting state. Their instruction counts can differ.

The choice of callee matters. With `pick` initially installed and a
successful callback, using `saved` returns object 12. Reading `target`
again in its place selects Echo, which rejects four arguments and
raises exception 7. If the callback raises, the final expression never
runs. The [ownership proof](../theories/Palladium/BlockCaptureOwnership.v)
and [safety theorem](../theories/Palladium/BlockCaptureSafety.v) start
with no extra root for `pick`. Its local slot keeps it live through
the callback.

The [forced steps](../theories/Palladium/BlockCaptureSteps.v)
use the [block rules](../theories/Palladium/BlockForced.v) to
expose the saved locals before each resumption. After 14 steps
on the successful switch path, or 13 if the getter raises,
the old picker has lost its last incoming edge. The
[collection proof](../theories/Palladium/BlockCaptureSweep.v)
shows that a sweep then preserves the picker through the local slot.
Omitting the slot permits retirement if nothing else roots it.
With `pick` initially installed and the getter returning, the
[complete execution](../theories/Palladium/BlockCaptureTrace.v)
takes 37 abstract stack steps for the saved version and 35 for
the version that reads again and raises. These counts exclude
the separate sweep.

A [`Block`](../theories/Palladium/Block.v) pairs an ordered list
of named initializers with a body ending in the same `Expr.Return`.
Slots have lexical scope through block exit. A name may shadow an
older one, whose root remains held. The model makes no claim about
the timing of finalizers for arbitrary Python assignments.

* The [compiler](../theories/Palladium/BlockCompiler.v) emits ordinary
  expression instructions for each initializer and the return.
  Saving a value places it at local index 0 and shifts the earlier
  indices by one. The [checker](../theories/Palladium/BlockCheck.v)
  tracks object and scalar slots. Its [result theorem](../theories/Palladium/BlockProgress.v)
  covers both sorts. A Python call boundary requires an object
  result or a raised exception.
* The [participant](../theories/Palladium/BlockControl.v) suspends
  a frame on nested calls, retaining the rest of the block. Its
  [execution proof](../theories/Palladium/BlockRuns.v) connects actual
  mixed calls to the named source, using the
  [expression steps](../theories/Palladium/SegmentRuns.v) and
  [their effects](../theories/Palladium/SegmentEffect.v).
  [BlockExact.v](../theories/Palladium/BlockExact.v) gives rules for
  exact initializer results.
* The [typing proof](../theories/Palladium/BlockTyping.v) checks
  runtime services at every reached world. A successful initializer
  [transfers its result root](../theories/Palladium/BlockRoots.v)
  to the slot. On exit, the [weakest precondition](../theories/Palladium/BlockWP.v)
  releases the slots while retaining the result or pending root.
  [BlockBody.v](../theories/Palladium/BlockBody.v) supplies the
  open body contract used by the [linker](../theories/Palladium/BlockProgram.v).

The [segment interface](../theories/Palladium/Segment.v) requires
the enclosing participant to preserve every ordinary instruction,
nested request and resumption. The [individual rules](../theories/Palladium/SegmentWP.v)
and [soundness proof](../theories/Palladium/SegmentSoundness.v)
serve both ordinary expression frames and blocks. Only the enclosing
code decides how to consume a completed expression.

A binding may extend the world with a private representation.
[BlockExtension.v](../theories/Palladium/BlockExtension.v) projects
the participant's own transitions. The [typing proof](../theories/Palladium/BlockLift.v)
and [entry rule](../theories/Palladium/BlockReadiness.v) then reuse
the public specification. Each nested call must preserve the binding's
invariant and project to a permitted public outcome. Private data may
change during the call.

### Branching on a saved value

[FlowCases.v](../theories/Palladium/FlowCases.v) lowers a conditional
call to a finite tree of instruction lists.

```python
def choose(x, flag, fn):
    saved = x
    return fn(saved) if flag else saved
```

Here the dispatcher checks that `flag` is one of two known Boolean
objects. The [branch instruction](../theories/Palladium/Flow.v)
accepts a runtime classifier for object identities and tests internal
scalars against zero. An unclassified object cannot take a step at
this instruction. A general Python operand needs a truth operation
with its own effects and possible exceptions before the decision.

[FlowSafety.v](../theories/Palladium/FlowSafety.v) proves `choice_safe`
for arbitrary live operands and the two flags in this graph. The
machine stays safe at every reachable state. There is a terminating
execution, and every completed run has the specified result, pending
indicator and live argument and result identities. These examples use
1 for false, 2 for true, 8 for the native Echo entry and 7 for the
fallback error.

| Arguments `x, flag, fn` | Result | What happened |
| --- | --- | --- |
| `1, 1, 1` | Return 1 | Skip the call even though `fn` cannot be called |
| `2, 2, 2` | Raise 7 | Attempt the call on that same object |
| `7, 2, 7` | Raise 7 | The pending exception also occurs twice in the arguments |
| `2, 2, 8` | Return 2 | Echo returns an independent root for the saved object |

The [checker](../theories/Palladium/FlowCheck.v) verifies operand
indices and sorts in both arms, including agreement on the return
sort. [FlowCompiler.v](../theories/Palladium/FlowCompiler.v) proves
that lowering preserves possible and required outcomes. The
[ownership rules](../theories/Palladium/FlowTyping.v) need evidence
for operations on each path the program can actually take.
[FlowServices.v](../theories/Palladium/FlowServices.v) uses a summary
of the test to select those obligations in its post-state.
[FlowWP.v](../theories/Palladium/FlowWP.v) releases the test temporary
while retaining each saved root, even when both name the same object.

The [machine](../theories/Palladium/FlowControl.v) suspends a segment
at a call and resumes with the saved branch and operands.
[FlowRuns.v](../theories/Palladium/FlowRuns.v) relates completed
executions to the source semantics. The [body proof](../theories/Palladium/FlowBody.v)
and [linker](../theories/Palladium/FlowProgram.v) use the shared stack
with abstract native entries. [FlowStraight.v](../theories/Palladium/FlowStraight.v)
proves that embedding a straight-line program preserves its completed
calls including nested callbacks. To add private runtime data, use
[FlowExtension.v](../theories/Palladium/FlowExtension.v) for the
participant's own steps and [FlowPrivate.v](../theories/Palladium/FlowPrivate.v)
to reuse the public proof when the binding's nested outcomes
[project to public ones](../theories/Palladium/FlowProjection.v).

### Short-circuit expressions

[Conditional.v](../theories/Palladium/Conditional.v) puts a decision
inside a larger expression. For example, `return f(x or y())` can use
the following input to `generate_routine`.

```coq
Conditional.Call (Conditional.Strict (Expr.Local "f"))
  [Conditional.Or (Conditional.Strict (Expr.Local "x"))
    (Conditional.Strict (Expr.Call (Expr.Local "y") []))]
```

The compiler saves `f` first and evaluates `x` once. It invokes an
installed truth service and uses its answer to select an arm.
If true, it passes the original `x` to the saved callable. If false,
it evaluates `y()` in the state left by the test and passes that
result instead. A failed test skips both calls and preserves the
test's final state and exception. `Conditional.And` reverses which
answer keeps the first operand. `Conditional.IfElse` gives two
independently chosen expressions.

* [ConditionalPlan.v](../theories/Palladium/ConditionalPlan.v) emits
  a tree of ordinary saves, decisions and `Expr.Return` statements.
  Its continuation exists only during compilation. It can duplicate
  residual code into both arms, so the tree can grow exponentially
  with successive decisions. Execution takes only one arm.
* [ExpressionRename.v](../theories/Palladium/ExpressionRename.v)
  separates user variables from compiler slots.
  [ConditionalSlots.v](../theories/Palladium/ConditionalSlots.v)
  preserves earlier temporaries, even when arms end with different
  numbers of allocated slots.
* The [truth service](../theories/Palladium/ConditionalTruth.v)
  occupies a rooted constant slot. The proof requires that its calls
  agree with the chosen truth relation on state and failures and
  return the runtime's identified Boolean objects on success.
  No global named `bool` is assumed to have that contract.
* [ConditionalCompiler.v](../theories/Palladium/ConditionalCompiler.v)
  preserves possible and required source evaluations through both
  compilation stages. `checked_term` connects object returns and
  exceptions to the shared stack's frame relation.
  [ConditionalExact.v](../theories/Palladium/ConditionalExact.v)
  gives local proof rules for a known test and the selected arm.

For two known locals, [ConditionalOperands.v](../theories/Palladium/ConditionalOperands.v)
recovers the shared [operand and guarded-length relations](../theories/Runtime/Condition.v).
A guarded raw length has a scalar result. Boxing it explicitly
makes it eligible for an object-returning frame.
[ConditionalChecks.v](../theories/Palladium/ConditionalChecks.v)
checks that boundary and exhibits a subtle progress requirement.
If a test can give either answer and the true arm has no size service,
a completed false branch still exists. Proving the whole program safe
requires progress at every state reached by a successful true test.

#### Rebinding during a truth test

[LazyModel.v](../theories/Palladium/LazyModel.v) and
[LazySafety.v](../theories/Palladium/LazySafety.v) check what happens
when the same name appears on both sides of a short-circuit operation.

```python
def outer(x, y):
    return target(x, x or target(y))
```

At entry, `target` is a two-argument Python function returning its
second argument. The receiver's Boolean method reads a descriptor
that changes `target` to unary Echo. It then returns its configured
Boolean unless the descriptor raised. This profile has a length slot
too. [Truth dispatch](../theories/Runtime/Truth.v) selects the Boolean
method first. [LazyService.v](../theories/Palladium/LazyService.v)
proves that the compiled truth call implements that relation by
running a frame on the same stack.

| Case | Inner call | Result |
| --- | --- | --- |
| Truth succeeds with true | Skipped | The original function returns `x` |
| Truth succeeds with false | Echo receives `y` | The original function returns `y` |
| Descriptor raises | Skipped | The exception escapes before the outer invocation |
| Entry after rebinding | Depends on the answer | The outer callable is unary and rejects two arguments |

Every case leaves Echo installed. [LazyOutcome.v](../theories/Palladium/LazyOutcome.v)
also proves the result with `and` in place of `or`. Its proof
uses the same code generator and [exact frame rules](../theories/Palladium/FlowExact.v).
The registration profile fixes `x` to the modeled receiver and allows
any live `y`, including `x` and the exception object.

After the update, [LazyGraph.v](../theories/Palladium/LazyGraph.v)
proves the original function survives tracing exactly when rooted.
[LazySupport.v](../theories/Palladium/LazySupport.v) updates the
namespace while retaining the outer caller's temporaries.
[LazyTyping.v](../theories/Palladium/LazyTyping.v) uses
[FlowOperands.v](../theories/Palladium/FlowOperands.v) to check the
second lookup in the changed state. The Iris theorem starts without
an extra reserve root for the original function. It proves safety,
existence of a terminating run and exact completed results, including
the live result or exception, the pending indicator and the changed
namespace. Echo here is the shared abstract native participant.

To substitute another implementation of Echo,
[ConditionalPath.v](../theories/Palladium/ConditionalPath.v) lets
the final argument have an arbitrary effect. Its actual result and
post-state flow into the captured function. On failure no outer
invocation occurs. For required observations the rule also asks for
progress of that invocation after every successful argument outcome.
[LazyBinding.v](../theories/Palladium/LazyBinding.v) proves the
truth and picker frame rules in an arbitrary extended world.
[LazyPath.v](../theories/Palladium/LazyPath.v) then reduces the
compiled example to the surviving calls, keeping their effects
relational. This allows a binding to choose fresh allocation
identities and update its own private state on the taken path.

### Generating a block from an expression

[Normalize.v](../theories/Palladium/Normalize.v) defines a second
lowering path for the same `Expr.Return` syntax. Apply
`normalize_body` to an expression body and feed the result to
`analyze_block` or `object_block`. The pass produces A-normal form,
with an explicit assignment for each evaluated subexpression. For
example, consider the following [method call](#holding-a-bound-method-through-a-class-edit).

```python
return x.target(switch(x))
```

Here is the generated block, with the code table lookup written
as `name_literal(0)`. The attribute lookup uses the runtime operation
`GetAttr` directly. A global named `getattr` plays no role.

```text
t0 = x
t1 = name_literal(0)
t2 = GetAttr(t0, t1)
t3 = switch
t4 = x
t5 = Call(t3, [t4])
t6 = Call(t2, [t5])
return t6
```

The two assignments from `x` can hold the same identity. The callee
in `t2` survives a class edit in `t5`. If that call raises, execution
skips `t6`. [NormalizeMethod.v](../theories/Palladium/NormalizeMethod.v)
checks the actual generated bindings, proves termination of this
program for every modeled class state and checks scalar results and
boxed arguments.

| Guarantee | Proof |
| --- | --- |
| Every generated slot has a fresh index disjoint from user names. Each operation reads earlier slots. | [NormalizeShape.v](../theories/Palladium/NormalizeShape.v) |
| Both possible and required evaluations agree, including mutations, early errors and argument order. | [NormalizeEval.v](../theories/Palladium/NormalizeEval.v) uses a [slot invariant](../theories/Palladium/NormalizeState.v) and [composition rules](../theories/Palladium/NormalizePlan.v) |
| Original and generated code return the same checked sort or both fail to check. The extra object check for Python entry also agrees. | [NormalizeCheck.v](../theories/Palladium/NormalizeCheck.v) uses the [expression query](../theories/Palladium/StaticEval.v), [block query](../theories/Palladium/StaticBlock.v) and [symbolic slot rules](../theories/Palladium/NormalizeStaticPlan.v) |
| Replacing every selected, checked Python body preserves completed calls in both directions, including the final world. The native participant can call back recursively. | [NormalizeRuns.v](../theories/Palladium/NormalizeRuns.v) |

Completed runs alone do not ensure progress.
[NormalizeReady.v](../theories/Palladium/NormalizeReady.v) transfers
the original frame's Iris proof to the generated program. For a
runtime with the standard Echo, Relay and error entries,
[NormalizeLink.v](../theories/Palladium/NormalizeLink.v) links the
generated stack to the **original** call contract.
[NormalizeSafety.v](../theories/Palladium/NormalizeSafety.v) reuses
the bound method proofs to establish safety, the final world,
the pending exception and liveness of the caller and result for
every modeled method history. For a different native participant,
[NormalizeOpen.v](../theories/Palladium/NormalizeOpen.v) gives the
Python side of the recursive linking proof. The [projection rule](#changing-a-global-during-native-reentry)
lets the binding keep a private state.

The transfer uses the `private_roots` protocol. A
[coverage lemma](../theories/Palladium/RootCoverage.v) temporarily
acquires each occurrence expected by the original operation and
returns those loans on either exit. The [ledger](../theories/Palladium/NormalizeLedger.v)
tracks identities even if several slots reference the same object.
[SegmentOperands.v](../theories/Palladium/SegmentOperands.v) and
[NormalizeOperands.v](../theories/Palladium/NormalizeOperands.v)
prove that reloading the operands restores the exact argument order.
[NormalizeServices.v](../theories/Palladium/NormalizeServices.v),
[NormalizeTransfer.v](../theories/Palladium/NormalizeTransfer.v) and
[NormalizeBody.v](../theories/Palladium/NormalizeBody.v) transport
the service obligations for every reached operation.

Generated locals last until block exit. This can extend lifetimes
beyond the last operand use. Runtimes that expose exact reference
counts or finalizer timing need additional reasoning about those
observations.

### Supplying captured arguments

[CloseArguments.v](../theories/Palladium/CloseArguments.v) binds
leading parameters of any block to existing constant slots. In the
[example](../theories/Palladium/CloseExamples.v), the body originally
takes `f, x, y, z`. Slots `[0, 1, 1]` supply `f, x, y`, so the caller
only passes `z`. Each load prepends a local. Loading `y` first, then
`x`, then `f` reconstructs the original local order. The two reads of
slot 1 get separate roots for the same object.

The [single-parameter rule](../theories/Palladium/CloseArgument.v)
rejects absent slots and prevents a duplicate formal from slipping
past lowering. [CloseCheck.v](../theories/Palladium/CloseCheck.v)
preserves the checked representation and rejection cases.
The [service proof](../theories/Palladium/CloseServices.v)
covers both internal operations and shared calls. The
[call rule](../theories/Palladium/CloseRuns.v) lets a client use the
original body proof with the captured identities prepended to the
arguments. These slots hold known object identities. A mutable
Python closure cell would need a separate read when it is used.

### Saving a scalar across a call

Consider this [internal block](../theories/Palladium/BlockScalar.v).
`RawLength` and `BoxInteger` are runtime operations. Compiling a Python
call to the builtin `len` this way still requires [callee evidence](#specializing-a-call-to-len).

```text
saved = RawLength(x)
item = switch(x)
return saved
```

The first initializer produces the bounded length 300. In the
[example runtime](../theories/Palladium/BoxedModel.v), the callback
changes a global binding that affects later measurements. The new
length is 7 in the cache-hit profile. Object 17 holds that integer.
Constructing an uncached integer raises exception 19 in this profile.

| Program | Result | Callback's edit |
| --- | --- | --- |
| Return the scalar directly to an internal caller | 300 | Kept |
| Return `BoxInteger(saved)` to Python | Raises 19 | Kept |
| Return `BoxInteger(RawLength(x))` to Python | Object 17 | Kept |
| Save `BoxInteger(RawLength(x))` before calling `switch` | Raises 19 | Never happens |

The [object executions](../theories/Palladium/BlockScalarRuns.v)
use nested Python frames. The [safety proof](../theories/Palladium/BlockScalarSafety.v)
also tests a callback that raises 7 after editing the binding and a
fresh measurement that raises 18. Moving a constructor earlier can
change which exception escapes. The [ownership derivation](../theories/Palladium/BlockScalarOwnership.v)
carries the [original bounded witness](../theories/Palladium/BlockWitness.v)
to the constructor without assuming the length stayed constant.

The [direct scalar proof](../theories/Palladium/BlockScalarRaw.v)
uses the exact effect of the same nested call as one abstract
transition. For this interface every reached operation must have
an outcome. [BlockObservation.v](../theories/Palladium/BlockObservation.v)
extracts a complete trace. [BlockAtomic.v](../theories/Palladium/BlockAtomic.v)
transfers roots along any complete trace, including an exceptional
exit that skips the remaining initializers. The
[graph theorem](../theories/Palladium/BlockSafety.v) covers every
possible outcome from the starting heap, and
[BlockRefinement.v](../theories/Palladium/BlockRefinement.v) exposes
the checked block as a reusable operation. The Python object entry
checker rejects the scalar return.

### Implementing a length slot with a block

A checked scalar block can implement a runtime slot directly.
[ScalarClosure.v](../theories/Palladium/ScalarClosure.v) binds
captured objects first and the receiver last. It obtains candidate
results from completed machine runs. [ScalarService.v](../theories/Palladium/ScalarService.v)
proves readiness at entry. In addition to checking the block, it
requires all reached operations to be enabled and each successful
result to lie within the length bounds. The
[entry and exit proof](../theories/Palladium/ScalarActivation.v)
keeps the receiver loan, releases the code, pool and captures,
and transfers the exception root on failure. Each occurrence gets
its own root even if several have the same identity.

[TransitionDispatch.v](../theories/Palladium/TransitionDispatch.v)
characterizes a selected handler by progress and a resource update
for every successor. [ScalarDispatch.v](../theories/Palladium/ScalarDispatch.v)
uses this rule to build the shared `generic_size_spec`. The
[example](../theories/Palladium/BlockLengthSlot.v) installs the
block above on object 2 with function 3 captured. Once the callback
edits the global namespace, the next lookup selects a primitive
handler. This dispatch policy belongs to the example. The block's
own measurement always uses a lower-level primitive.

* The [service proof](../theories/Palladium/BlockLengthService.v)
  exposes both the size and boxed-size contracts. The
  [projection rules](../theories/Palladium/ScalarObservation.v)
  yield a numeric result with a pending error indicator, or an object
  through the integer constructor. The latter has exactly the same
  completed outcomes and worlds as the `BoxSaved` shared-stack program.
  These are logical contracts. A concrete C implementation still
  needs its ABI and memory proofs.
* The [register caller](../theories/Palladium/BlockLengthClient.v)
  makes an alias and issues two measurements. They give 300 then 7
  in the successful case. A failure on either read aborts the program,
  even if it intended to return the first result. The
  [typing rules](../theories/Palladium/ScalarClient.v) use
  [world refinements](../theories/Palladium/WorldEvidence.v)
  for each measurement, and the
  [trace rules](../theories/Palladium/ScalarTrace.v)
  give two, three or four outer steps. These count each runtime
  operation as one step.

### Generating a scalar length method

A runtime can also compile a single expression into a scalar
entry. [NormalizeScalar.v](../theories/Palladium/NormalizeScalar.v)
transfers the input loans, captures, service proofs and numeric
range. [NormalizeSize.v](../theories/Palladium/NormalizeSize.v)
uses those facts to prove `generic_size_spec` for a caller's choice
of length relation. Only a selected slot needs a ready body. The
missing-slot case has its own obligation.

The [worked method](../theories/Palladium/NormalizeLength.v)
computes `RawLength(GetAttr(x, NameLiteral(0)))`. The descriptor for
`trigger` installs Echo before returning `x` or raising. The second
operation measures the result using the lower-level `graph_length`
service, so it can observe the change without invoking itself.
The scalar runtime has no integer constructor. The
[boxed service](../theories/Palladium/NormalizeLengthService.v) supplies
one separately, using the same generated code for measurement.

| Path on receiver 2 | Numeric result | Boxed result |
| --- | --- | --- |
| Descriptor raises | −1 and pending 7 | Exception 7 |
| Measurement raises | −1 and pending 18 | Exception 18 |
| Construction fails | 300 with clear indicator | Exception 19 |
| Cached object | 7 with clear indicator | Owned integer 17 with payload 7 |

All four paths end with Echo installed. The
[client proofs](../theories/Palladium/NormalizeLengthClient.v) use
arbitrary receiver handles. The numeric contract only compares
numbers and exception identities, so two equal sizes can carry
different proofs of their bounds.

### Replacing a nested body with a length service

```python
def read(x):
    return target(x)
```

This [caller](../theories/Palladium/NestedMeasure.v) reads a
rebindable global. Callable 5 implements boxed length and captures
`switch` from its constant pool. Callable 8 is the native Echo
participant. Three implementation choices expose different steps.

| Choice | Implementation of callable 5 | Caller when the global is 5 |
| --- | --- | --- |
| Expanded | Save the raw length, call the captured function on the shared stack, box the saved value | Dynamic call |
| Compressed | Run the length service and construct an integer | Dynamic call |
| Inlined | Same as Compressed | Measure and box directly |

The [expanded proof](../theories/Palladium/NestedExpanded.v)
uses an actual nested Python invocation. The
[compression proof](../theories/Palladium/NestedCompression.v)
relates all unary calls to the boxed runtime action. It uses
[BlockSingle.v](../theories/Palladium/BlockSingle.v) to reuse the
one-expression proofs. The [caller proof](../theories/Palladium/NestedCaller.v)
justifies specialization and proves equal final worlds and outcomes.

An initial call on object 2 can raise 19 on integer construction or
7 in the getter. Both leave Echo installed. A subsequent call after
the error is handled reads the new binding and returns 2 itself.
The proof rules out treating Echo as the length builtin. Each
implementation has its own [service](../theories/Palladium/NestedServices.v)
and [ownership](../theories/Palladium/NestedOwnership.v) obligations.
[Safety](../theories/Palladium/NestedMeasureSafety.v) covers both the
caller and a direct unary invocation on any live object. This is
agreement on the declared runtime observations. The implementations
can expose different frame stacks during callbacks.

The [exact trace proof](../theories/Palladium/NestedMeasureTrace.v)
also exposes the committed change. After the [expanded
call](../theories/Palladium/NestedExpandedSteps.v) to `switch`, the
namespace already selects 8. Both suspended frames are present and
the innermost one still holds the saved 300. An exception at this
point skips construction. On success, construction sees 300 and
raises 19 even though a fresh measurement would return 7.

| Initial binding and outcome | Expanded steps | Compressed steps | Inlined steps |
| --- | ---: | ---: | ---: |
| Length, construction raises 19 | 31 | 13 | 6 |
| Length, getter raises 7 | 26 | 12 | 5 |
| Echo, returns object 2 | 11 | 11 | 11 |

These counts describe the stack semantics. The [compact
implementation](../theories/Palladium/NestedCompactSteps.v) takes
one step for the entire measurement service, including its nested
effects. They give no timing guarantee. The proof factors out
[closure entry](../theories/Palladium/CloseTrace.v),
[resumption and unwinding](../theories/Palladium/BlockResume.v) and
[the dynamic caller](../theories/Palladium/NestedCallerSteps.v).

### Holding a bound method through a class edit

```python
def outer(switch, x):
    return x.target(switch(x))

def switch(x):
    return x.trigger
```

Suppose the descriptor for `trigger` replaces the class's `target`
method and returns `x`. The original function returns `self`. The
replacement tries to call its explicit argument, which is a
non-callable object in this example.

On the first call Python evaluates `x.target` before `switch(x)`.
The function descriptor allocates a fresh wrapper containing the
original function and receiver. After the class edit the wrapper
calls that function with **two occurrences of the same object**.
The first call returns `x` with its own root. The next lookup
creates a different wrapper, calls the replacement and raises
exception 7. If `trigger` itself raises after the edit, the class
change remains visible and the caller skips the invocation.

[CapturedArguments.v](../theories/Palladium/CapturedArguments.v)
and [CapturedFrame.v](../theories/Palladium/CapturedFrame.v)
compile a forwarding frame for any fixed positional arity. The
frame reads its callable and a prefix from its own pool. The
remaining arguments come from locals. This adapter is one possible
implementation of a wrapper. Its [method specialization](../theories/Palladium/CapturedMethod.v)
proves agreement with [the shared method protocol](../theories/Runtime/Methods.v)
on a known target. A custom getter can instead return any callable,
which receives exactly the explicit arguments. A same-named
instance attribute can also shadow a function descriptor.

| Proof | What to check |
| --- | --- |
| [Graph](../theories/Palladium/BoundGraph.v) and [descriptors](../theories/Palladium/BoundDescriptor.v) | Fresh identities and lookup of `target` and `trigger` through rooted code names |
| [Program](../theories/Palladium/BoundProgram.v) and [ownership](../theories/Palladium/BoundOwnership.v) | Only a registered wrapper uses the adapter. [Materialization](../theories/Iris/Methods.v) exchanges temporary roots for two strong edges and a root for the wrapper |
| [Typing](../theories/Palladium/BoundTyping.v) and [safety](../theories/Palladium/BoundSafety.v) | The caller keeps the saved method across the nested call. All argument loans are returned on both exits |
| [Exact calls](../theories/Palladium/BoundResults.v) and [tests](../theories/Palladium/BoundCases.v) | The first and second calls have different outcomes. Delaying lookup changes the first result |
| [Stack trace](../theories/Palladium/BoundTrace.v), [reachability](../theories/Palladium/BoundReach.v) and [sweep](../theories/Palladium/BoundSweep.v) | The saved root can be the only path to the original function. A collector running against this ledger preserves the wrapper, both captured edges and the complete forwarding pool |

The example keeps an allocation history and defers collection.
The sweep proof is a separate test of the actual suspended frame's
root ledger. The machine does not insert a sweep between instructions.

## Specializing a call to len

Consider `return len(switch())`. Evaluation captures the callable
before `switch()` runs. The argument can change the binding of
`len` and the length of the object it returns. Only the callable
can be determined early. Measurement still happens after the
argument finishes.

[LengthSpecialize.v](../theories/Palladium/LengthSpecialize.v)
checks the returned call against a snapshot. To justify the rewrite,
`length_evidence` requires two facts.

1. Resolving this name object at entry succeeds with the recorded
   callable and leaves the world unchanged. An effectful lookup
   stays in the program.
2. Invoking that callable with one argument implements
   [boxed size](../theories/Runtime/Boxing.v) in every world.
   The size and integer constructor can themselves mutate or raise.

The first premise is about the world at the call site. The second
is about the behavior of the captured identity. In
[LengthGuard.v](../theories/Palladium/LengthGuard.v), the argument
changes how the original identity responds. Rewriting on the basis
of its entry behavior alone would return a different object.

Try the [rebindable builtin](../theories/Palladium/ExpressionRebinding.v)
and its [checked cases](../theories/Palladium/LengthSpecialCases.v).

```coq
From Stdlib Require Import List.
From SnakeEyes.Palladium Require Import ExpressionLength ExpressionRebinding
  LengthSpecialize LengthSpecialCases.

Example specialize_here :
  length_evidence api integers (inspect_length (initial Normal)) (initial Normal) /\
  optimize_at (initial Normal) = explicit_length argument /\
  optimize_at (changed (initial Normal)) = program.
Proof. split. apply inspect_sound. split. reflexivity. reflexivity. Qed.
```

At the next activation the checker sees the replacement and keeps
the dynamic call. It also leaves a missing global or builtin alone,
so a failed lookup can still skip the argument. The pass uses its
snapshot only for the outermost returned call.
[FrameSpecialize.v](../theories/Palladium/FrameSpecialize.v) proves
that specialization preserves lowering success, standalone safety
given constructor progress, and the set of frame exits. The
`specialized_entry` rule interprets nested calls on the actual stack.

### The scalar and object paths

`Expr.Return (Expr.RawLength x)` computes a bounded
[scalar length](../theories/Runtime/Length.v). On success there is
no object root for its numeric result. A Python caller wanting an
integer uses `Expr.Return (Expr.BoxInteger (Expr.RawLength x))`.
The second operation runs [`MakeInt`](../theories/Runtime/Integral.v).
It transfers a result root even when the integer comes from a cache.

[FrameBoxing.v](../theories/Palladium/FrameBoxing.v) and
[FrameMeasure.v](../theories/Palladium/FrameMeasure.v) compose the
independent size and [constructor contracts](../theories/Iris/Boxing.v).
[ScalarSafety.v](../theories/Palladium/ScalarSafety.v) needs only
the size contract. In [BoxedScalar.v](../theories/Palladium/BoxedScalar.v)
two locals alias object 2. Reading the second yields scalar 300
with both loans intact, for **any** choice of constructor. In the
failing allocation profile the corresponding object call raises 19.

### Two implementations on the shared stack

```python
def run(switch, x):
    return target(switch(x))
```

[BoxedProgram.v](../theories/Palladium/BoxedProgram.v) reuses the
global and descriptor from the preceding rebinding example. Here
callable 5 implements a unary length operation.
[FrameBuiltin.v](../theories/Palladium/FrameBuiltin.v) derives its
behavior from executing the selected body. An argument that succeeds
returns receiver 2. The [model](../theories/Palladium/BoxedModel.v)
gives that receiver length 300 before the switch and, in the cache
hit profile, length 7 afterward. Measuring too early would turn a
successful call into an exception.

| Entry and behavior | Result or pending exception | Dynamic steps | Checked steps |
| --- | --- | ---: | ---: |
| Callable 5, cache hit | Integer 17 with payload 7 | 24 | 16 |
| Argument raises | Exception 7 | 14 | 12 |
| Measurement raises | Exception 18 | 21 | 14 |
| Construction raises | Exception 19 | 22 | 15 |
| Already rebound to Echo | Receiver 2 | 20 | 20 |

Every exit leaves Echo installed. These counts describe the
abstract stack. [BoxedSteps.v](../theories/Palladium/BoxedSteps.v)
exposes the caller's saved operands at the switch. The dynamic path
keeps a root for callable 5. The checked path resumes at the measure
instruction. Both start with the same [heap](../theories/Palladium/BoxedHeap.v)
and private cache and error roots.
[BoxedTyping.v](../theories/Palladium/BoxedTyping.v) types both
callers with the same argument rule.
[BoxedRuns.v](../theories/Palladium/BoxedRuns.v) proves
`same_boxed_result` for the two linked machines and
`boxed_adequacy` for safety, final state and liveness.
[BoxedCases.v](../theories/Palladium/BoxedCases.v) recovers the
original source statement and rules out stale evidence after a call.

## Checking a callable at invocation

An effectful lookup has to run, even when the compiler knows what
object it will return. A second opportunity to specialize arises
**after** evaluating the arguments.

```python
def run(switch, x):
    return target(switch(x))
```

The [example namespace](../theories/Palladium/LateLookup.v)
increments a counter on each attempted read. If the read fails,
the counter remains incremented and `switch` never runs. Otherwise
the caller holds the captured callable while `switch` runs.

[Invocation.v](../theories/Palladium/Invocation.v) adds a pure test
at the shared stack's dispatch point. The test receives the
captured callable, the evaluated argument list and the latest world.
A hit proposes a specific Python frame or native entry. A miss
uses the original dispatcher. The [example guard](../theories/Palladium/LateDispatch.v)
can replace a unary Python identity frame with the abstract native
[Echo entry](../theories/Palladium/InvocationEcho.v).

| What happens during evaluation | What the dispatcher does |
| --- | --- |
| The mapping refuses the lookup | No call takes place |
| The getter changes the global, then raises | The saved target is released without calling it |
| The getter changes the global, and the saved callable still selects the identity frame | The guard selects Echo and returns the owned argument |
| The same saved identity now selects Relay | The guard misses. Relay calls the argument, which raises through the fallback |

[ExpressionExact.v](../theories/Palladium/ExpressionExact.v) and
[FrameExact.v](../theories/Palladium/FrameExact.v) support short
proofs that expose each operand's exact result and successor world.
[LateResults.v](../theories/Palladium/LateResults.v) uses those
rules for the original call.
[LateTyping.v](../theories/Palladium/LateTyping.v) and
[LateSafety.v](../theories/Palladium/LateSafety.v) verify ownership
on the checked stack. [LateCases.v](../theories/Palladium/LateCases.v)
combines these results and disproves a guard that assumes the old
implementation survives the argument.

### Calling getattr through an alias

```python
target = getattr

def read(x, fetch):
    return target(x, fetch())

def read_default(x, make_default, key):
    return target(x, key, make_default())
```

Both [callers](../theories/Palladium/GetattrCases.v) resolve `target`
through the module using a rooted name in the code table. The
[model](../theories/Palladium/GetattrModel.v) starts with object 5 as
the builtin. A call to `fetch` reads `x.trigger`. Its data descriptor
installs a different function at `target` before returning or raising.
The outer invocation still receives the callable saved before that read.

[GetattrGuard.v](../theories/Palladium/GetattrGuard.v) checks the saved
identity and the name's text payload in the world at invocation. The
proof must establish that the identified callable implements
[positional getattr](../theories/Runtime/BuiltinGetattr.v) and that the
field service agrees with its getter for recognized names. The guard
can then serve a two-argument call directly. Every other shape takes
the ordinary call path. [GetattrSource.v](../theories/Palladium/GetattrSource.v)
gives the source-level rule with explicit callee effects, including a
failed lookup or an argument that prevents invocation.

| Situation | Result in the example |
| --- | --- |
| The saved builtin receives the string `"trigger"` | The getter runs again and returns the receiver |
| Resolution happens after the replacement | The replacement returns the name object |
| The builtin receives the receiver as its name | The checked getter raises the modeled `TypeError` |
| The descriptor raises while computing the name | The new binding stays installed and there is no outer invocation |

The last two arguments of `read_default` have different roles. The
[default call](../theories/Palladium/GetattrFallback.v) always runs
before a successful invocation, even on an eventual hit. An exception
there escapes immediately. During [optional lookup](../theories/Palladium/GetattrDefault.v)
the runtime may clear an `AttributeError` and return the saved default.
[GetattrSuppressed.v](../theories/Palladium/GetattrSuppressed.v)
proves that `target(x, key, x)` can return an owned alias of `x`
while preserving the descriptor's mutation. A non-string key still
raises with a default.

The [Iris entry proof](../theories/Iris/BuiltinGetattr.v) derives a
selected body contract from ordinary and optional lookup services,
a reference operation and an arity error service. On a miss, it takes
a separate reference to the default after cleanup. A hit already
supplies the result root. All input loans survive either path.

[CallAgreement.v](../theories/Palladium/CallAgreement.v) transfers
individual steps, finite traces, typing and safety under equality of
the invocation relations. The [typing derivation](../theories/Palladium/GetattrTyping.v)
keeps the earlier operands rooted and yields safety for the
[pair](../theories/Palladium/GetattrSafety.v) and the
[three-argument caller](../theories/Palladium/GetattrFallbackSafety.v).
These expression proofs treat each invocation as an abstract runtime
operation. The [CPython tests](../examples/c_functions/check_c_functions.py)
exercise the same cases with a native Echo. They also check that
`ValueError` from a descriptor propagates through the default form.

### Positional getattr on the shared stack

[GetattrService.v](../theories/Palladium/GetattrService.v)
receives a list of evaluated arguments. For a pair or triple it
requests the receiver and name lookup on the shared stack. The
suspended continuation stores an optional third identity. A pair
forwards a missing-attribute exception. A triple clears that exception
and returns a new reference to the saved object. Other errors pass
through. Calls with the wrong argument count take a separate error
transition before requesting lookup.

[GetattrRuns.v](../theories/Palladium/GetattrRuns.v) identifies the
completed requests. [The contract equivalence](../theories/Palladium/GetattrContract.v)
uses the two-argument reader's agreement with attribute lookup and
the slot route of optional lookup. It connects the stack body to
the same [builtin action](../theories/Runtime/BuiltinGetattr.v) and
[component contracts](../theories/Iris/BuiltinGetattr.v) used above.

[The Iris proof](../theories/Palladium/GetattrWP.v) lends each
positional argument separately. [On resumption](../theories/Palladium/GetattrResume.v),
a matched error must have a cleanup successor. Every such successor
restores a clear indicator. Only then does the service copy the saved
default. The [graph instance](../theories/Palladium/GetattrGraph.v)
covers an acquired reader root and an existing arity exception.
[GetattrExtension.v](../theories/Palladium/GetattrExtension.v)
permits a nested lookup to change private implementation state and
keeps that state unchanged during the service's own transitions.

### When a default can raise

```python
def eager_read(read, x, key, make):
    return read(x, key, make(x, "field"))
```

[The checked caller](../theories/Palladium/EagerProgram.v) receives
both callables at entry. Pass `getattr` as `read`. The maker can be
the same `getattr` or a Python function `first(a, b)` that returns
`a`. A data descriptor on `x.field` replaces its own class entry and
either returns itself through Echo or raises. The replacement lets
the next lookup see an instance value. With `key = "field"`, the
[filter boundary](../theories/Palladium/EagerSchedule.v) is visible.

| Maker | Getter behavior | Final outcome |
| --- | --- | --- |
| `first` | Returns itself | Original descriptor |
| `getattr` | Returns itself | Instance value |
| `first` | Raises `AttributeError` | Default object `x` |
| `getattr` | Raises `AttributeError` | Same exception escapes |
| Either | Raises a different exception | Same exception escapes |

The class change survives in every row. With `key = "target"`
and a successful inner `getattr`, the outer lookup misses.
Its default is now the only caller-held root of the unlinked
descriptor. [EagerLink.v](../theories/Palladium/EagerLink.v)
proves the pair, triple and caller contracts over the same graph.
[EagerSafety.v](../theories/Palladium/EagerSafety.v) proves safety
and a terminating run for every live choice of inputs, including
aliases. It also characterizes which caller roots retain the
descriptor after a sweep in the replacement state.

[The dispatcher proof](../theories/Palladium/EagerDispatch.v)
establishes the full builtin evidence at identity 10. Its checked
shortcut applies to two-argument text lookups. The outer call
keeps ordinary three-argument dispatch, including when the caller
passes the unbound getter instead. [EagerResults.v](../theories/Palladium/EagerResults.v)
proves exact public outcomes from the executable schedule.
[The stack with generated Echo](compiled-callbacks.md#calling-the-getter-twice)
also realizes those outcomes, including the case where the two calls
to C receive distinct objects.
The [native test](../examples/c_functions/check_c_functions.py)
checks callback order, identity, a subclass of `AttributeError`,
`ValueError`, a non-string name and the unbound getter case.

### Choosing the optional lookup after the default runs

[GetattrOptional.v](../theories/Palladium/GetattrOptional.v)
extends the pair shortcut to three arguments. It inspects the saved
callable, name and receiver in the world left by evaluation of the
default. It keeps ordinary dispatch if the callable or key lacks
the required evidence. The operation can have two implementations.

* A direct probe returns an object, reports absence, or propagates
  a final exception. Absence returns the caller's default.
* A slot lookup can raise a matching error. The implementation
  clears the pending error and returns the default in the world
  left by cleanup.

`after_success` requires proof of the callee and name only after
a successful prefix. [EagerOptional.v](../theories/Palladium/EagerOptional.v)
uses it to reduce both nested `getattr` calls to slot operations
when both callable arguments identify the builtin. Only the
second lookup uses an exception filter. [The ownership proof](../theories/Palladium/GetattrOptionalSafety.v)
retains the original argument roots and pending indicator.

Sometimes even the runtime relations used by two implementations
agree only when reached from a particular caller.
[AtEntry.compatible](../theories/Palladium/ExpressionAgreement.v)
compares each instruction on the current stack and world and
requires the same comparison after every successful outcome.
An exception skips the remaining instructions. The proof transfers
semantic typing, frame execution and safety, with the same step
counts and intermediate worlds by [sequential agreement](../theories/Palladium/SequentialAgreement.v).

Consider the [optional probe example](../theories/Palladium/GetattrProbe.v)
with `return target(x, key, make_default())`. Initially `target`
is `getattr` and only a slot lookup is available. In `changed_global`,
evaluating the default returns `x` and rebinds `target`. In this
new state, a direct probe can report absence without raising.
The [checked caller](../theories/Palladium/GetattrProbeSafety.v)
then returns `x` and leaves the new binding in place. A shortcut
that chose the slot at entry also returns `x`, but clearing the
error reinstalls the old global. This example uses an abstract
cleanup callback to show why an unchanged return identity alone
does not justify the shortcut.

Both profiles have safety proofs from initialized graphs.
[ExpressionFilter.v](../theories/Palladium/ExpressionFilter.v)
derives progress and ownership for a lookup with an evaluated
default from the original lookup contract and a pending-error
release contract. The [slot-only proof](../theories/Palladium/GetattrRebind.v)
moves the error into the pending indicator, releases that root
and restores the old global while the frame still holds its
arguments. Each permitted cleanup outcome must support copying
the saved default into a separate result root.

### Reusing a proof inside another call

```python
def nested(x, fetch):
    return target(target(x, fetch()), target(x, fetch()))
```

With the same module as above, two calls with identical source text
need different proofs. The outer call and the first argument save
object 5 before the first `fetch()` runs. That call changes `target`
to object 8. The first argument still uses the builtin and yields
`x`. The second argument looks up object 8 and returns the string
`"trigger"`. The saved outer builtin therefore reads `x.trigger`.
[Replacing both inner calls](../theories/Palladium/GetattrNestedResults.v)
would pass `x` as the name and raise `TypeError`.

[ExpressionContext.v](../theories/Palladium/ExpressionContext.v)
describes a single position in an expression. Its `Site.reaches`
predicate follows the [successful prefix](../theories/Palladium/ExpressionReach.v)
to that position. For a positional argument this includes the callee
and every previous argument. If a prefix raises, the skipped position
needs no guard evidence. `Site.substitute` lifts an equivalence at
the reachable worlds through the surrounding expression, preserving
possible executions and universal safety.

The [getattr rule](../theories/Palladium/GetattrContext.v) uses a
callee with a known identity and no visible lookup effects. It checks
the guard in the world after both argument expressions run.
[GetattrNested.v](../theories/Palladium/GetattrNested.v) uses this
rule twice to derive a summary for the example. The
[machine theorem](../theories/Palladium/ContextAgreement.v) applies
the summary to the original guarded instructions, which still evaluate
and retain every callable. It gives no permission to drop a hidden
reference early.

[ExpressionOperandFrame.v](../theories/Palladium/ExpressionOperandFrame.v)
gives the corresponding Iris rule for a private root ledger.
`subexpression_frame` applies an ordinary expression proof above
arbitrary earlier operands. The [depth theorem](../theories/Palladium/ExpressionDepth.v)
shows that lowered code can only consume operands it produced.
On success the continuation receives the new result above the saved
operands. A pending exception skips the continuation.
[GetattrNestedSafety.v](../theories/Palladium/GetattrNestedSafety.v)
applies the existing two-argument proof at both sites, with different
saved operands, and proves safety from the initialized graph.

### When an unread argument keeps a descriptor alive

```python
def watch_read(test, x, keep, first, visit):
    return first(test(x, "field"), visit(x.field))
```

The [lowered caller](../theories/Palladium/PresenceProgram.v) never
reads `keep`. Still, it matters whether the caller passed `x` or the
descriptor as that argument. The getter removes itself from the class
and returns itself. A subsequent read now reaches the instance field.
The descriptor's finalizer overwrites that field.

| Saved callable | `keep` | Result | What `visit` sees |
| --- | --- | --- | --- |
| `getattr` | Either | Descriptor | Original field |
| `hasattr` | Descriptor | `True` | Original field |
| `hasattr` | `x` | `True` | Field written by the finalizer |

The [presence operation](../theories/Runtime/BuiltinHasattr.v)
discards a successful lookup result before producing a boolean.
A lookup miss gives `False`. Other errors propagate. In the last
row the discard releases the descriptor's last root. In the first
row the result itself protects the descriptor while `visit` runs.

[PresenceRoots.v](../theories/Palladium/PresenceRoots.v) checks
the last-owner prediction against every root in the model, including
the names table, current operands and all arguments. The proof assumes
immediate finalization at the last root and a finalizer with the specific
field update above. [The safety theorem](../theories/Palladium/PresenceSafety.v)
proves which identities still survive collection when the frame returns
and its input loans belong to the caller again. `cannot_ignore_alias`
rejects the release path with a live argument alias even when the caller
requires no particular result. It uses a general [argument liveness
lemma](../theories/Palladium/ExpressionLoans.v) for both return and raise.

[The native test](../examples/c_functions/check_c_functions.py)
checks release ordering with a weak reference. An argument can keep
the descriptor alive until the frame returns. A returned descriptor
then lasts until the caller drops that result. Other implementations
can use different finalization schedules.

### Forwarding local operands to a guarded native call

```python
def use(name, test, keep, x):
    return test(x, name)
```

[PairFrame.v](../theories/Palladium/PairFrame.v) checks the argument
count and lowers the call to three local loads in the order 1, 3, 0.
[PositionalLoans.v](../theories/Palladium/PositionalLoans.v) justifies
forwarding those caller loans directly. For an arbitrary number of
arguments, the rule needs as many occurrences of each identity as
the call uses, including the callable. Distinct local names suffice
even if their contents alias. A single `x` loan generally cannot
supply both arguments in `f(x, x)`. Unused arguments and the code
identity stay rooted throughout the call.

[GuardedPair.v](../theories/Palladium/GuardedPair.v) requires the
saved callable to be identified at invocation and the name to have
a known string payload. A cached decision requires proof that it
still agrees with the current world. For `hasattr`,
[PresenceClients.v](../examples/c_functions/PresenceClients.v)
composes two generated C wrappers using the [Iris contract](../theories/Iris/BuiltinHasattr.v).
The checked lookup returns a scalar status. Only a successful
status calls `client_constant` to acquire a new reference to `True`
or `False`. A nonmatching exception stays pending.

[PresenceInstall.execute](../examples/c_functions/PresenceInstall.v)
ties that call contract to the checked frame's result and final world.
[PresenceCall.v](../examples/c_functions/PresenceCall.v) applies it
to a hit, a miss, a non-string name and a rebound callable. The last
two use the general interpreter. These are proofs at the binding
interface. They assume the C API contracts, handle loans, and a
fallback implementation for the remaining calls. They do not install
this dispatch as a physical native participant on the mixed stack.
The [native checker](../examples/c_functions/check_c_functions.py)
also runs the two wrappers together when passed the lookup and
constants libraries after the fields library.

The [counted implementation](../examples/c_functions/PresenceBound.v)
discharges both C service contracts under narrower assumptions.
[Presence.v](../implementations/cpython/Presence.v) executes
`PyObject_HasAttrWithError` or `PyMapping_HasKeyWithError` from
the pinned interpreter. The saved status survives `Py_XDECREF`,
including the call to a finalizer on the last mortal release.
[PresencePhysical.v](../examples/c_functions/PresencePhysical.v)
relates that release to the graph. The reusable profile requires
that the release relation also permit an unchanged world when a
reference survives.

[PresenceConstant.v](../examples/c_functions/PresenceConstant.v)
uses the actual `Py_GetConstant` table read for IDs 1 and 2. The
saturated physical count lets the result acquire its own logical
root without changing the header. The caller still supplies the
initialized table and count resources, the optional lookup, the
last-owner callback and the general interpreter on guard misses.
`retained_frame` specializes this proof to the descriptor example
with `keep` protecting the descriptor.

### Running the presence check inside an expression

In `first(test(x, "field"), visit(x.field))`, the call to
`test` finishes before the second lookup. For `test = hasattr`,
[PresenceContinuation.evaluate](../examples/c_functions/PresenceContinuation.v)
proves the two outcomes below with the checked C wrappers. Both calls
produce the same `True` singleton.

| Unread local | Descriptor count returned by the getter | What `visit` observes |
| --- | --- | --- |
| `keep = x` | 1 | The finalizer's replacement, object 11 |
| `keep = descriptor` | 2 | The original instance value, object 13 |

[ServiceSite.v](../theories/Palladium/ServiceSite.v) splits a typed
expression at a single instruction. The prefix supplies the operand
roots, including the saved `first`. The service must return those
roots and a separate result or pending exception in its updated
world. On success the suffix consumes the result. On failure it
never starts and the pending exception stays rooted.

[PresenceRootCount.v](../examples/c_functions/PresenceRootCount.v)
counts the descriptor occurrences after the getter replaces its class
entry. This profile requires the getter to expose a physical header
with exactly that count. [PresenceLast.v](../examples/c_functions/PresenceLast.v)
follows the nullable decrement into the deallocator only at zero.
The caller supplies the getter and the last-owner deallocator contract.
[PresenceLiteral.v](../examples/c_functions/PresenceLiteral.v)
checks the address read from the constant table and acquires the
logical result. [PresenceResume.v](../theories/Palladium/PresenceResume.v)
then recovers the original expression trace with its saved arguments.
The proof returns the physical resources at the service boundary.
It uses Palladium's abstract semantics for the later lookup,
`visit` and `first`.

#### When the getter mutates the class and raises

[PresenceFailure.v](../theories/Palladium/PresenceFailure.v)
uses the same caller with `keep` protecting the descriptor. The
getter replaces its own class entry and raises. In both cases
the checked C lookup writes a null output pointer and leaves
the class mutation in place.

* For `AttributeError`, the matching exception loses its pending
  root. The service reads the `False` singleton from the table.
  Now `visit` sees the original instance field and `first`
  returns `False`.
* For a different exception, the original exception remains
  pending. Neither later call runs. This path needs no entry
  for the constant getter and no initialized constant table.

[PresenceFaultRoots.v](../theories/Palladium/PresenceFaultRoots.v)
tracks the exception before and after filtering.
[PresenceFaultSafety.v](../theories/Palladium/PresenceFaultSafety.v)
proves safety from the initial graph. The
[generated-client proof](../examples/c_functions/PresenceFaultClient.v)
checks the null-tolerant decrement without assuming a decrement
service for a non-null object. It still takes the optional lookup
as a premise. [ServiceResume.v](../theories/Palladium/ServiceResume.v)
extracts a complete abstract continuation from the typing judgment
and accounts for all temporary roots. This uses the bound on
straight-line instructions. The native service's own termination
remains a separate question.

#### Replacing the optional lookup premise with CPython code

[PresenceWalk.found and PresenceWalk.failed](../examples/c_functions/PresenceWalk.v)
extend both programs through the extracted body of
`PyObject_GetOptionalAttr`. The proof requires a Unicode name and a
receiver whose current `tp_getattro` is `PyObject_GenericGetAttr`.
[OptionalAttrRoute.v](../implementations/cpython/OptionalAttrRoute.v)
checks the Unicode flag and compares the actual slot pointer.
It returns both header loans before the descriptor code runs.

[OptionalAttr.v](../implementations/cpython/OptionalAttr.v) calls
`_PyObject_GenericGetAttrWithDict` with a null dictionary argument
and `suppress=1`. It stores the result in the output slot and reads it
back. A hit produces status 1. Only a null result requires
`PyErr_Occurred`. [PresenceIndicator.v](../examples/c_functions/PresenceIndicator.v)
follows that call through the thread-local cell, the thread's pending
exception instance and its type. The result is 0 when the indicator
is clear and −1 when it still holds an exception. The physical
instance and Palladium's pending root refer to the same identity in
the error case.

[PresenceServices.v](../examples/c_functions/PresenceServices.v)
also derives the [public optional lookup contract](../theories/CAPI/Lookup.v)
for a profile restricted to generic receivers. This supports both
`client_optional_attr`, which returns the owned hit, and the checked
presence service, which discards it. The remaining
[descriptor walk contract](../implementations/cpython/OptionalAttrApi.v)
covers the inner lookup, filtering of matching errors, callbacks
and the corresponding heap and indicator updates. The generator
checks the member offsets and function types against the pinned
C headers. It uses a fixed-signature adapter for the invalid-name
diagnostic, outside the verified Unicode path, and compares the
compiled object code before and after that adaptation.

#### Calling a custom attribute slot

A Unicode name can itself be callable. The
[native fixture](../examples/c_functions/inspect.c) builds two types
whose `tp_getattro` slots are the existing C functions `client_echo`
and `client_relay`. The first returns its second argument, while the
second calls it. The same expression `hasattr(x, name)` can therefore
execute a Python callback through the second slot.

[OptionalAttrCustom.v](../implementations/cpython/OptionalAttrCustom.v)
rules out the three distinguished generic, type and module getters,
then checks the function pointer. [OptionalAttrCall.v](../implementations/cpython/OptionalAttrCall.v)
invokes it with `x` and `name`. The callback gets the header loans back
before it runs. The call can change the receiver's type or slots.
A subsequent lookup must read the current slot again.

* [PresenceEcho.balanced](../examples/c_functions/PresenceEcho.v)
  follows the translated checked client through CPython's presence and
  optional lookup bodies. The installed Echo calls `Py_IncRef` and returns
  the name itself. Discarding this result restores the same count and
  upper word, provided the initial count is positive and the incremented
  count still fits a signed 32-bit integer.
* [PresenceRelayExceptions.exceptional](../examples/c_functions/PresenceRelayExceptions.v)
  uses the translated Relay. Its premise covers one `PyObject_CallNoArgs`
  invocation that raises and leaves a specified world and exception.
  [OptionalAttrExceptions.v](../implementations/cpython/OptionalAttrExceptions.v)
  reads the current exception type, checks it against `PyExc_AttributeError`
  through CPython's subtype test and, on a match, clears the indicator
  before releasing the old exception reference. This release may have
  further effects. A nonmatch leaves the very same exception pending and
  returns −1. The native test checks identity as well as the callback
  count on the hit, suppressed and propagated paths.

[PresenceName.exceptional](../examples/c_functions/PresenceName.v)
uses the same name header to establish both Unicode support and a
disabled vectorcall flag. [OptionalAttrNoArgs.v](../implementations/cpython/OptionalAttrNoArgs.v)
runs `PyObject_CallNoArgs`, obtains the thread and follows the vectorcall
dispatcher to the slower `tp_call` adapter. It passes an empty argument
array and a signed count of zero. The remaining callback premise starts
at that adapter.

[OptionalAttrCustomApi.v](../implementations/cpython/OptionalAttrCustomApi.v)
derives the shared optional lookup contract for these slot semantics
when an implementation provides the raw getter action, including the
physical result pointer, and the exception services. In this profile
the output cell holds a pointer even for a null result. Type construction,
the Python callback's execution and memory loans for runtime services
remain explicit boundaries of the proof.

#### When the name changes the lookup slot

```python
def run(test, x, name, first, visit):
    return first(test(x, name), visit(x.field))
```

[NameSlot](../theories/Palladium/PresenceReroute.v) checks this caller
with `test` bound to `hasattr`. The local `name` is a callable
`str` subclass instance, identity 14. The ordinary string in the
code's name table is identity 6. Both contain the text `"field"`.
The first call passes the local to Relay, which calls that exact
object. Its implementation overwrites the class field, restores
generic attribute lookup and raises. The example models just the
initial custom call on this name and the subsequent generic read.

* On `AttributeError`, `test` returns `False` and the next lookup
  finds the instance's existing field. The caller visits identity 13
  and returns the same `False` singleton.
* On `RuntimeError`, the caller transfers the same exception instance
  and skips the later lookup, `visit` and `first`. Both paths keep
  the class update.

[NameSafety.safe](../theories/Palladium/PresenceRerouteSafety.v)
establishes safety from the initial graph. It distinguishes the
name's argument and operand roots from the literal's root. During
the callback the class drops its edge to the name and both caller
roots survive. The [continuation proof](../theories/Palladium/PresenceFaultSafety.v)
is shared with the earlier descriptor example.

[RerouteClient.evaluate](../examples/c_functions/PresenceRerouteClient.v)
uses the generated C call chain for `test`. The remaining
`tp_call` adapter contract specifies this callback's class change
and raised exception. The physical state in the postcondition is
the one just after `test`. The Palladium execution accounts for the
subsequent calls, including the final observation log.
[Native checks](../examples/c_functions/check_c_functions.py) run
the same program with ordinary `hasattr` and with the checked C
client and constant lookup.

### Following the positional fallback to a saved slot

When no vectorcall function is available, the positional fallback
takes a signed argument count and a pointer to an array.
[wp__PyObject_MakeTpCall](../implementations/cpython/MakeTpCall.v)
proves the generated body for null keyword arguments. The proof
returns the loans to the callable's class and `tp_call` field before
it requests any further operation. The C local has already saved the
target. Changing the type during a later effect cannot redirect
this invocation.

* With no target, the dispatcher reports a non-callable object and
  returns null without reading the array.
* With a target, it [packages the arguments](../implementations/cpython/MakeTpCallPrepare.v)
  first. Tuple allocation failure bypasses the recursion guard.
* A [failed guard](../implementations/cpython/MakeTpCallInvoke.v)
  skips both the callback and the matching leave. After a successful
  guard, the saved slot receives the callable, argument tuple and
  null keyword dictionary. The thread leaves recursion on both
  normal and exceptional returns.
* The [cleanup rule](../implementations/cpython/MakeTpCallFinish.v)
  carries the exact result bytes across the tuple release. The result
  checker sees the state after any reentrant effects of that release.

The component lemma exposes the selected operations as one-shot
continuations. Their proofs supply argument bounds, array ownership,
the callback's behavior and exception protocol. The generator splits
one nested assignment to the two keyword locals in an excluded branch
and compares the original and rewritten object code.

### Checking the zero-argument path through the class change

[SlotClient.evaluate_slot](../examples/c_functions/PresenceSlotClient.v)
uses the same `first(test(x, name), visit(x.field))` program and
postcondition as `RerouteClient.evaluate`.
[The shared dispatcher](../implementations/cpython/MakeTpCallVector.v)
reads the current thread, observes that this callable name has no
vectorcall function, and uses the same `Py_TYPE` and result checker
for both dispatch paths. The extra steps are now visible.

1. [Packaging](../implementations/cpython/MakeTpCallTuple.v) uses
   `_PyTuple_FromArray` with a null array and zero count. The result
   is the runtime's empty tuple singleton. Its saturated count allows a
   read share to be handed to a nested call and returned unchanged.
   The final `Py_DECREF` uses the unsigned sign-bit adapter.
2. [The recursion proof](../implementations/cpython/MakeTpCallBudget.v)
   takes an initial signed budget between zero and `INT32_MAX`.
   Entry decrements it even at zero. The callback receives both
   [header loans](../examples/c_functions/PresenceSlot.v), the selected
   slot field, the tuple share and the nested thread state. It may
   change the receiver's class attributes as in the example.
3. After the callback raises, the generated leave restores the budget.
   Tuple release and `_Py_CheckFunctionResult` preserve the pending
   exception. The outer filter clears only the matching error.
   [The general rule](../implementations/cpython/MakeTpCallNoArgs.v)
   also supports normal owned results and guard rejection. Rejection
   requires a proof of overflow reporting.

Here `slot_tp_call` itself is still the user-directed callback contract.
It must implement the class change and set the chosen pending error.
The proof does not assume that every string subtype has this behavior.

### Resolving Python's call slot

[implement_slot_tp_call](../implementations/cpython/SlotTpCallBinding.v)
proves a C binding of the same
[`item_call_spec`](../theories/Iris/ItemCalls.v) and
[`framed_method`](../theories/Runtime/CallFrame.v) as the
[language-independent implementation](../theories/Iris/CallFrame.v).
The frame type is a parameter. For instance, a positional proof can
use `positional_frame`. A packed proof can retain the identities of
the actual argument tuple and keyword dictionary. Only the C
projection chooses pointers, maps arguments to these two handles and
returns the caller's loans. The result gets its own reference even
when it aliases an argument. The `returns` predicate may be trivial
or require stronger facts about the result bytes.

The [slot body](../implementations/cpython/SlotTpCall.v) obtains the
thread and [takes the address](../implementations/cpython/SlotTpCallFrame.v)
of the interned `__call__` name inside the interpreter runtime.
[lookup_method](../implementations/cpython/SlotTpLookup.v) invokes
[lookup_maybe_method](../implementations/cpython/MethodLookup.v).
That lookup consults the receiver's type, ignoring any instance
attribute named `__call__`. There are three observable outcomes.

| Lookup | Next C operation |
| --- | --- |
| Method descriptor with the unbound flag set | `_PyObject_Call_Prepend` inserts the receiver |
| Bound or otherwise prepared callable | `_PyObject_Call` receives the original arguments |
| Null result | `PyErr_Occurred` checks for an existing exception. Only a clean miss calls `PyErr_SetObject` with `AttributeError` and the interned name |

A failed lookup leaves the output flag unread. On either exit from
[invocation](../implementations/cpython/SlotTpCallInvoke.v), the
temporary method is released after saving the result. The
[service proof](../implementations/cpython/SlotTpCallService.v)
permits a descriptor getter or a [method release](../implementations/cpython/SlotTpCallModel.v)
to change the world. A getter failure preserves its own exception.
The [linking obligations](../implementations/cpython/SlotTpCallApi.v)
include the type-table search, descriptor and target effects,
missing-error reporting, and the thread and indicator storage.
These are explicit assumptions on each runtime implementation.

### A callable name with a shadowed method

[SlotProgram.evaluate](../examples/c_functions/PresenceSlotProgram.v)
discharges the earlier `slot_tp_call` premise using the generated
Python type slot. Consider the distinction

```python
name.__call__ = shadow
assert name.__call__ is shadow
name()  # special lookup on type(name)
```

[The graph](../theories/Palladium/PresenceCallName.v) supplies both
candidates. Explicit lookup in the instance finds object 8. The slot
instead obtains descriptor 36 from class 18. This extension has a
closed heap, and erasing the additional attributes and private
identities recovers the caller's graph. The same proof treats three
different implementations of the class entry.

| Class entry | Prepared target | Where the mutation and exception occur |
| --- | --- | --- |
| Method descriptor | 36 with the name as its sole argument | Method body |
| Getter returning callable 39 | 39 with no arguments | Returned callable |
| Raising getter | None | Getter itself |

[The caller's obligation](../examples/c_functions/PresenceSlotName.v)
is linear and specific to the target returned by lookup. A failing
getter needs no call proof. In every case the reader class changes
before the error. An `AttributeError` is consumed, giving `False`
and allowing `visit(x.field)` to observe the old instance field.
A `RuntimeError` bypasses both calls and preserves its identity.
[Native cases](../examples/c_functions/check_c_functions.py) check the
event order, the instance shadow and both exception paths using
`hasattr` and the checked C client.

The theorem connects the generated C dispatch to the same exact
effect as the Palladium program. It still takes contracts for type
search, descriptor operations, the selected method body and releases.
The class changes in those effects have no assumed C memory layout.
The example describes one name object and its known slots.

### Passing the borrowed receiver to a vector function

[DispatchProgram.evaluate](../examples/c_functions/PresenceDispatch.v)
continues the direct method-descriptor case into CPython's
`_PyObject_Call_Prepend`. The selected name method has its own
vectorcall function even though the name object had none. Its
[callback proof](../examples/c_functions/PresenceSlotVector.v)
receives a one-element borrowed array containing the name itself.
The result checker sees the changed state and pending exception before
the outer slot releases its target.

[The local packing rule](../implementations/cpython/Prepend.v)
supports any zero to four tuple items. CPython reserves five pointer
slots, inserts the receiver once, and [copies the tuple entries](../implementations/cpython/PrependCopy.v)
with the existing byte-level model of `memcpy`. Zero bytes still
require valid source and destination addresses. Pointer provenance
and aliases survive the copy. The temporary array is loaned to the
callback, which must return it even after failure.
[Entry and cleanup](../implementations/cpython/PrependArray.v)
preserve the private remainder of the array. The generated C code
compares the pointer with its local array before returning.

The [dictionary dispatcher](../implementations/cpython/VectorDict.v)
handles a null keyword dictionary here. The C short-circuit test
skips `PyDict_GET_SIZE`. The direct vector path forwards the raw
count and flags. The `tp_call` fallback receives the masked count.
For this packing route there is no offset flag and no spare slot
before the first argument. The [installed services](../implementations/cpython/PrependServices.v)
share the tuple accessor, vector helpers, copy implementation and
result checker with the outer dispatcher. The singleton's zero length
comes from separate evidence about `ob_size`.

[The general packing rule](../implementations/cpython/PrependApi.v)
handles any positional tuple satisfying the storage predicate. A
fractional read of the inline pointer bytes and the header's address
prove that adding one receiver and multiplying by the pointer width
fit the respective C integer types. There is no extra length premise.
Five or more tuple items take the [heap route](../implementations/cpython/PrependLarge.v).
Distinct occupied bytes prove that the new buffer and local array
have different addresses. The free operation consumes the allocation
ticket after a return or an exception from the callback.

[The allocator specialization](../implementations/cpython/PrependReserve.v)
uses the generated `PyMem_Malloc`, `PyMem_Free` and `PyErr_NoMemory`
bodies. It assumes a fixed installed allocator with matching callback
contracts. Allocation failure leaves the tuple accessible, installs
the selected `MemoryError` on the current thread and skips the callback.
The reserve is available to the callback on success. The linked
`DispatchProgram` itself only needs the local route.

[The native test](../examples/c_functions/check_c_functions.py) invokes
`target(*args)` through a callable name with 0, 1, 3, 4, 5, 6 and 32
positional arguments. It checks order, repeated identities, an alias
of the receiver, and reference counts after normal and exceptional
exits. The formal proof covers allocation failure without forcing the
running interpreter to run out of memory.

### Calling the getter's result

[RouteProgram.evaluate](../examples/c_functions/PresenceRoutes.v)
checks all three versions of the callable name. The same outer C
reader, relay and Python type slot run before the descriptor choice.
If the getter raises, no vector target or inner call service is needed.
When the getter supplies a callable, [the slot proof](../examples/c_functions/PresenceSlotBound.v)
follows `_PyObject_Call` and `_PyVectorcall_Call` to that callable.
The original name stays rooted while the callee receives zero
arguments. A direct method descriptor instead receives the name
in its first argument slot.

[The tuple route](../implementations/cpython/BoundVector.v) passes
an address inside the existing tuple, with the offset bit clear.
It short-circuits the dictionary check for null keywords and returns
the callee's value directly. This branch needs a valid result or a
pending exception from the callee itself. The surrounding dispatcher
still checks its own result. [The tuple loan](../implementations/cpython/BoundVectorLoan.v)
works for fractional shares and zero items, retaining the address
bound even for the empty array.

[The public client proof](../implementations/cpython/BoundClients.v)
uses the generated `client_kwargs` with a null keyword argument
through `PyObject_Call`. [Its adapter](../implementations/cpython/BoundCallbacks.v)
uses the same target and callback contracts as `PyObject_Vectorcall`.
[Unpacking](../implementations/cpython/BoundArguments.v) supplies
one loan per positional occurrence and evidence that invoking those
objects refines the packed operation for this tuple identity. The
tuple loan is restored in the resulting world, including on error.
A separate owned result can alias any argument. This proof specializes
to a known vector target and positional arguments.

If the object has no vector target, [the ordinary call path](../implementations/cpython/BoundSlot.v)
reads `tp_call`. A missing slot invokes the noncallable diagnostic.
A present slot runs only after [the recursion check](../implementations/cpython/BoundRecursion.v)
admits it. Both a value and an exception from the slot pass through
the leave operation and the result checker. A rejected entry returns
with its pending error without calling the slot or leaving a second time.
The argument tuple stays borrowed throughout.

[The packed client](../implementations/cpython/PackedClients.v) takes
the same positional tuple through `PyVectorcall_Call`.
[That dispatcher](../implementations/cpython/PackedCall.v) reads
`tp_vectorcall_offset` directly. Only a positive offset permits
a pointer-sized copy. A nonpositive offset or a null function word
routes to [a TypeError report](../implementations/cpython/PackedCallError.v)
with the current type name, even if `tp_call` would succeed. The
formatter effect is a premise. [A resolved vector target](../implementations/cpython/PackedCallLoan.v)
provides the field evidence that excludes both errors, so this client
reaches the same `_PyVectorcall_Call` body and positional callback
contract as the ordinary call. The packed client requires that target
up front.

With a dictionary, [`wp_vectorcall_kwargs`](../implementations/cpython/KeywordDispatch.v)
uses [the inline count](../implementations/cpython/DictCount.v). An
empty dictionary goes directly to the positional callback. For a
nonempty one, [the unpack protocol](../implementations/cpython/KeywordProtocol.v)
hands a new argument array and names tuple to the dispatcher. A failed
unpack returns immediately without reading the names output. On success
[the count](../implementations/cpython/KeywordCount.v) includes only
positional inputs, with the high bit set for a writable scratch slot.
[The generated caller](../implementations/cpython/KeywordInvoke.v)
keeps the callback's result across cleanup, then checks it against the
exception indicator. The component proof assumes contracts for
`_PyStack_UnpackDict`, its release helper, the registered callback
and the checker.

[The shared relation](../theories/Runtime/PackedArguments.v)
describes the expansion independently of any stack representation.
The release order is positional values, keyword values, then the
names tuple. Each occurrence counts separately. The keys stay reachable
through the tuple. [The ownership proof](../theories/Iris/PackedArguments.v)
lends additional key roots to an existing vector callback and closes
those loans in its return world. Disposal can then mutate that world
while preserving the result or pending exception. Using this sequence
as a packed call requires a refinement proof, since an arbitrary packed
callee could expose the source tuple or dictionary itself.

[The two generated clients](../implementations/cpython/KeywordClients.v)
recover their original contracts for absent, empty and nonempty keyword
dictionaries. `run_client_packed` uses the vector target evidence
required by `PyVectorcall_Call`. `run_client_kwargs` uses
`PyObject_Call` with the additional
[ordinary slot and noncallable obligations](../implementations/cpython/KeywordSlot.v).
The [public dispatch proofs](../implementations/cpython/KeywordPublic.v)
also provide a common specification when the caller already knows
the receiver has a vector target.

For a nonempty dictionary [the helper contract](../implementations/cpython/KeywordLoad.v)
returns the copied arguments in their original order or reports a
preparation error. The saved function pointer needs a contract at the
post-preparation world. Its [scratch permission](../implementations/cpython/KeywordArray.v)
covers raw bytes because the extra word from the allocator may be
uninitialized. A pointer-valued prefix admits the earlier vector
contract. [The cleanup rule](../implementations/cpython/KeywordRelease.v)
recovers the result in the new world after all temporary releases.
The two public proofs are conditional on these services, the registered
callbacks and the implementation of the result checker.

The [generated unpacker](../implementations/cpython/StackUnpackTuple.v)
first reads `ma_used`. Its [overflow test](../implementations/cpython/StackUnpackSize.v)
is equivalent to requiring that the entire allocation, including the
scratch word, fit in a signed `Py_ssize_t` byte count. The signed
subtraction in the guard stays in range even for a larger keyword count.
Overflow reports a memory error without calling the allocator.
Failure to allocate the values array reports the same error. If
creating the names tuple fails, the helper frees the untouched values
block and propagates the tuple allocation error. Every such failure
leaves the names output alone. Only success enters the copy phase.
The two loops use a local named `i` in disjoint C scopes. The generator
renames the positional index and checks that compiler output agrees.

After allocation [the copy rule](../implementations/cpython/StackUnpackStart.v)
splits the block into a scratch word, positional cells and keyword
cells. Each positional occurrence gets its own `_Py_NewRef` call.
At zero length [the positional loop](../implementations/cpython/StackUnpackCopy.v)
leaves the input pointer alone, including a null pointer.
The [private tuple write](../implementations/cpython/TuplePut.v)
verifies the actual `PyTuple_SET_ITEM` inline on a writable cell.
It supplies neither a bounds check nor an old-reference release.
The caller establishes a fresh slot by extending an initialized prefix.
The [key check](../implementations/cpython/StackUnpackMask.v)
reads the Unicode subclass bit of the current key's type. One failed
check suffices to clear the bit for the rest of the traversal.

[The full unpacking proof](../implementations/cpython/StackUnpack.v)
threads two indices through the [generated loop](../implementations/cpython/StackUnpackWalk.v).
A dictionary cursor can skip holes. The destination index advances
once per key and value pair. Each row gets one new reference to its
key and one to its value, even after an earlier key failed the string
check. On success the header points at the names tuple and the array
holds the positional arguments followed by keyword values. An invalid
key instead takes the [TypeError and cleanup path](../implementations/cpython/StackUnpackExit.v).
These are component proofs with contracts for allocation, reference
acquisition, cursor steps, error reporting and cleanup. The input
loans must support the advertised number of rows after tuple allocation,
including any effects of allocation. The [native regression](../examples/vectorcall/check_vectorcall.py)
checks sparse input, `str` subclass identity, repeated arguments,
and invalid keys at the beginning, middle and end.

[The unpacking service](../implementations/cpython/StackUnpackApi.v)
implements `kw_load` for nonempty dictionaries. The general
`wp_unpack_snapshot` theorem fixes just the two counts before allocation.
The [tuple constructor](../implementations/cpython/StackUnpackFactory.v)
uses the generated `PyTuple_New` with a tuple allocator and tracker.
[The source loans](../implementations/cpython/StackUnpackLoans.v) then
establish the actual inputs at traversal. Even if earlier allocation
reentered the interpreter, a claim about particular keys and values
must hold at this later point.

[The cursor proof](../implementations/cpython/StackUnpackCursor.v)
uses `dict_next_spec` and promotes each borrowed key and value before
advancing. It derives the key check from the same dictionary model as
`valid_keywords`. [Publication](../implementations/cpython/StackUnpackPublish.v)
lets the runtime exchange the retained keys for tuple edges via a
ghost update after the last row. It supplies the resulting names
tuple, a live reference for each value and a single cleanup permission.
On invalid input [the error path](../implementations/cpython/StackUnpackResult.v)
sets the exception first, then drops the whole argument list, accounting
for any effects of release. Only a valid tuple can reach the callback.

[The counted specialization](../implementations/cpython/StackUnpackCounts.v)
uses the generated memory dispatchers and `_Py_NewRef` through
`Py_INCREF`. Each increment acquires a root, including for a repeated
or immortal object. The allocator's host callbacks, dictionary access,
the tuple publisher and the exception service remain explicit
obligations of this specialization.

The [counted cleanup implementation](../implementations/cpython/StackFreeCounts.v)
discharges the release helper for a counted object graph.
[The generated loop](../implementations/cpython/StackFree.v) reads
the tuple length before any decrements and visits only the still-live
suffix. [The binding proof](../implementations/cpython/StackFreeBinding.v)
implements the ordered Iris drain, so repeated values require repeated
roots. After the last value, [the tail helper](../implementations/cpython/StackFreeMemory.v)
recovers the full allocation from the caller's returned share and the
scratch bytes, frees it through `PyMem_Free`, and decrements the names
tuple. The `FreeNoDecRef` suffix refers to skipping the individual
values. The proof uses the checked unsigned immortality test and accepts
a reentrant deallocator on a last mortal release. It requires the
installed allocator and host free service, a tuple length loan valid
after the callback, a representable total count, and one temporary
root for each copied reference. A pending exception survives every
step.

[The native test](../examples/vectorcall/check_vectorcall.py) clears
both dictionaries during a call. One keyword value then survives solely
in the temporary array. Its finalizer makes a nested packed call with
new keywords during cleanup. The outer return keeps the same object
identity, and a raised exception keeps its identity too. The test also
checks rejection of a non-string key without invoking the callback.

### Reading twice through a suspended caller

```python
def read_twice(pick, read, x):
    return pick(read(x, "field"), read(x, "field"))
```

[Reads.stack](../theories/Palladium/DoubleRead.v) runs this caller, a
two-argument picker and a Python descriptor getter. Passing the
[descriptor service](#calling-a-descriptor) as `read` gives the
two-argument attribute lookup profile. Each lookup requests its
own dispatch on the shared stack. The getter replaces the descriptor
on the class and either raises or forwards itself through native Echo.
The new class attribute lets the instance attribute win the next
lookup. Echo here is the abstract native participant. The
[generated C version](compiled-callbacks.md#choosing-between-two-reads)
uses the same frame proofs.

[OpenOperandFrame.v](../theories/Palladium/OpenOperandFrame.v)
keeps earlier operands rooted while a later operand makes a nested
request and resumes. [DoubleReadTyping.v](../theories/Palladium/DoubleReadTyping.v)
uses one proof of `read(x, "field")` in both argument positions.
[double_read_contract](../theories/Palladium/DoubleReadLink.v)
gives the outer caller its three loans back, with an independent
result root or a pending exception. This works when both callable
parameters refer to the same object.

[double_read_summary](../theories/Palladium/DoubleReadGuard.v)
identifies completed runs of the registered caller with
`return pick(x.field, x.field)` for the known reader. The proof checks
each invocation and lets the first getter change the second lookup.
[Passing the picker itself as the reader](../theories/Palladium/DoubleReadResults.v)
leaves the class untouched, even with a getter that would have raised.

[double_read_safe](../theories/Palladium/DoubleReadSafety.v) proves
safety, a terminating execution, the final fields and the precise
lifetime of the descriptor after tracing from the caller's roots.
It survives through an unchanged class or through the first result
when the picker selects it. A raising getter commits the class change
and skips the picker. The graph has no traceback edges. The
[native test](../examples/c_functions/check_c_functions.py) clears
the traceback before checking the weak reference.

[ReadProgram.both](../theories/Palladium/DoubleReadProgram.v)
computes the exact outcome for arbitrary `pick`, `read` and `x`
in this registry. [The classification](../theories/Palladium/DoubleReadPlan.v)
uses the actual class and name tables to show that the only pair
that can request a getter is receiver 2 with name 6. The program
composes all three applications through [EffectProgram.bind](../theories/Runtime/EffectProgram.v),
so errors preserve prior changes and skip later requests. The
[mixed execution theorem](compiled-callbacks.md#every-choice-of-reader-and-picker)
establishes the same behavior under the generated Echo.

### Why recursive calls require two checks

The general proof compares the two entries on hits with an explicit
relation for [nested requests](../theories/Runtime/OpenExecution.v).
[LocalFrame.v](../theories/Palladium/LocalFrame.v) reduces that
premise to the source frame's behavior. Proving agreement under the
original nested calls gives inclusion of the checked program's
finite outcomes in the original ones. This direction suffices to
[reuse the caller's contract](../theories/Palladium/InvocationContracts.v)
once the new implementation has its own safety and ownership proof.

To recover every original outcome, also establish agreement under
the new nested calls. [InvocationRuns.v](../theories/Palladium/InvocationRuns.v)
then proves equality of terminating results, world and pending
exception from any stack state, including suspended callers.

[InvocationCycle.v](../theories/Palladium/InvocationCycle.v) shows
why this matters. Suppose the original implementation of `f(f)`
returns `f`. A proposed replacement runs `def again(x): return x(x)`.
With the old nested call, the replacement looks correct. Installed
at that same call site it recurses forever.
[InvocationCycleSafety.v](../theories/Palladium/InvocationCycleSafety.v)
proves safety and arbitrary finite prefixes, with one more suspended
caller every four steps. No finite call returns or raises. The
example uses the abstract stack, which has no recursion limit.

### Choosing Python or native callbacks

What if the same relay sometimes runs as Python and sometimes enters
a native extension? [CallbackFrames.v](../theories/Palladium/CallbackFrames.v)
adds two checked Python frames to an existing registry.

```python
def echo(x):
    return x

def relay(g):
    return g()
```

The choice sees the selected native entry, the callable identity, its
already evaluated argument and the current world. It can redirect a
unary Echo or Relay call. Existing Python calls, unknown callables and
other arities follow the old dispatcher. `PythonCallbacks.evidence`
proves agreement for **any** nested call relation. This discharges
both checks above, including mutation and exception propagation by
`g()`. The proof preserves the final public world and result. Step
counts and binding-private effects can differ.

[CallbackFrameSafety.v](../theories/Palladium/CallbackFrameSafety.v)
separately proves stack safety for checked callers with live code
objects, unary native entries and an explicit error fallback.
[NestedFrames.v](../theories/Palladium/NestedFrames.v) applies both
results to a chain of thunks of arbitrary finite depth. The same Relay
can take different paths at successive levels. Every policy admits
a run and fixes the same outcome, either the Echo argument or the
pending exception from calling an unsupported object. Existing
frames retain their own saved inputs if the policy changes mid-run.

### Changing implementations during argument evaluation

```python
def routed(use, x):
    return use(use(x).trigger)
```

The outer call saves `use` before evaluating the inner call.
The [getter](../theories/Palladium/SavedGlobalModel.v) updates
the namespace. On success it returns the same `x`. Both calls
then receive exactly the same callable and argument identities.
Their implementations can differ because the outer dispatch sees
the new namespace. If the getter raises, its update survives and
the outer call never runs.

[FieldPath.v](../theories/Palladium/FieldPath.v) composes effectful
receiver and name evaluation with attribute lookup.
[RoutedField.v](../theories/Palladium/RoutedField.v) derives the
result and records the seven instructions. The [sort check](../theories/Palladium/RoutedAnalysis.v)
succeeds, but checking only calls cannot justify the field read.
[RoutedTyping.v](../theories/Palladium/RoutedTyping.v) proves that
operation with the original graph update rule.

[FrameRedirect.v](../theories/Palladium/FrameRedirect.v) transports
the caller's ownership proof to a new registry using inclusion of
completed nested calls. The shared stack must still establish progress
and ownership for each new callee. [CallbackSubstitution.v](../theories/Palladium/CallbackSubstitution.v)
discharges those obligations for the Echo and Relay choices.
[RoutedSafety.v](../theories/Palladium/RoutedSafety.v) obtains a
machine run and Iris safety for every policy.

One lifetime detail matters. The registry holds a separate root for
the replacement code. [RoutedSweep.v](../theories/Palladium/RoutedSweep.v)
proves that after rebinding, a sweep keeps code 6 exactly when it or
the old target 5 is rooted. The registry can therefore let 5 go.
This is a separate collector rule. The example run does not insert a
collection into the getter.

## Keeping native state private

A Python proof can describe only the public world `W`. A binding may
work with a larger world `V` that also records allocations or other
effects. To reuse the proof, give a view `V → W` and establish the
[projection conditions](../theories/Palladium/FrameProjection.v).

* **Ordinary instructions** must make progress whenever the public
  operation can. Every implementation step must project to an allowed
  public step with the same result. The binding must update its
  private resources on both exits.
* **Nested calls** run on the shared stack. Every completed call must
  project to a public call with the same result or pending exception
  and the projected final world. The linked implementation supplies
  the call's safety proof and restores its own resources. A nested
  call can change both parts of the world.

[FrameLift.v](../theories/Palladium/FrameLift.v) separates the
binding's Iris resource from the Python frame's root ledger. Aliased
arguments keep their original multiplicities. [FrameReadiness.v](../theories/Palladium/FrameReadiness.v)
then transfers the typing proof to the actual dispatcher. Clients
usually apply `stack_frame_product` from
[FrameProducts.v](../theories/Palladium/FrameProducts.v) when the
only change is an extra component of the world. This direction
allows the binding to implement a subset of the permitted public
results. It makes no termination claim.

Consider the same `return target(switch(x))` expression. Add a
[private log](../theories/Palladium/PrivateCallbacks.v) to the
fallback for unsupported calls. The example stores its length.
Assume `n` previous global reads and `k` previous rejections.

| Execution | Public result | Global reads | Private count |
| --- | --- | --- | --- |
| Global lookup fails | Raise object 7 | `n + 1` | `k` |
| Descriptor changes the global and raises | Raise object 7 | `n + 1` | `k` |
| Saved callable delegates to Relay, which calls an unsupported object | Raise object 7 | `n + 1` | `k + 1` |
| Saved callable returns its argument | Return object 2 | `n + 1` | `k` |

[PrivateTrace.v](../theories/Palladium/PrivateTrace.v) proves that
adding the log preserves public executions in both directions,
including prefix lengths and suspended callers.
[PrivateFallback.v](../theories/Palladium/PrivateFallback.v)
reuses the public Python proofs and verifies the private update at
the external service. [PrivateSafety.v](../theories/Palladium/PrivateSafety.v)
allows a client to keep an observation across the call. Here the
client keeps a lower bound on a [monotone counter](../theories/Palladium/PrivateCounter.v)
while the binding owns the authority to advance it.
[PrivateExample.v](../theories/Palladium/PrivateExample.v) proves
the exact outcomes above, termination and safety, including a live
root for the result or pending exception.

### Changing a global during native reentry

[RelayBinding.v](../theories/Palladium/RelayBinding.v) uses an
abstract native Relay that calls its argument with no arguments.
Echo returns its argument with a new reference. The two captured
identities below come from the thunk's rooted pool. Each use of
`target` resolves a global in the current world.

```python
def outer(thunk):
    return target(thunk)

def thunk():
    return captured_echo(captured_x.trigger)
```

The descriptor for `trigger` sets the global `target` to Echo. It
can then return the receiver or raise. [RelayResult.v](../theories/Palladium/RelayResult.v)
proves the outcomes of `outer(thunk)`.

| Initial target | Descriptor action | Outcome | Final target |
| --- | --- | --- | --- |
| Relay | Set target, return receiver | Return receiver 2 | Echo |
| Relay | Set target, raise | Raise exception 7 | Echo |
| Echo | Skipped | Return thunk 3 | Echo |

On the first path, the native relay stays suspended until the thunk
finishes calling Echo. On the second, the descriptor raises before
the call to Echo. A fresh call after the error has been cleared
will use the last row if cleanup preserves the namespace.

[RelayTyping.v](../theories/Palladium/RelayTyping.v) uses a
[frame rule](../theories/Palladium/FramePolicy.v) to retain both
captures across the original lookup and descriptor proofs. Neither
capture keeps Relay 5 alive. The [invocation rule](../theories/Palladium/ReturnInvoke.v)
fixes the effects of evaluating the callee and arguments and leaves
the final call relational. [RelaySafety.v](../theories/Palladium/RelaySafety.v)
proves safety and exact termination on the generated block stack for
all three paths, with a live result or pending exception.

[NormalizeProjection.v](../theories/Palladium/NormalizeProjection.v)
combines frame projection and A-normalization. Prove the Python
body against the public world, then establish the private invariant
at entry and preserve it over ordinary steps and nested calls. The
result is an open proof of the generated frame. A native participant
must separately implement its entries against the shared call
contract. The abstract example above makes no assumptions about
native pointer values or stack space.

### Clearing an exception and retrying a call

[RelayRetry.v](../theories/Palladium/RelayRetry.v) puts a one-shot
handler around the whole call to `outer(thunk)`. The handler consumes
the pending reference after a failed first call. It runs the same
lowered code again, so global lookup observes the namespace left by
cleanup. The second call can raise. In this example each descriptor
invocation writes Echo before returning or raising.

| Cleanup after the first error | What the second call does | Outcome |
| --- | --- | --- |
| Keep Echo installed | Echo returns its argument | Return the thunk, identity 3 |
| Restore Relay with a successful descriptor | Relay calls the thunk and Echo returns the receiver | Return identity 2 |
| Restore the raising behavior | The descriptor writes Echo again and raises | Propagate exception 7 |

The [cleanup proof](../theories/Palladium/RelayCleanup.v) models
these assignments while both functions remain live. It permits all
three as nondeterministic successors and proves the complete set of
outcomes. For runtimes with finalizers the release relation must
account for their effects.

[SequentialRetry.v](../theories/Palladium/SequentialRetry.v)
wraps any sequential machine that reports results and exceptions.
It treats cleanup as one runtime step. The [WP embedding](../theories/Palladium/SequentialEmbedding.v)
and [trace decomposition](../theories/Palladium/SequentialRuns.v)
let the interpreter reuse the original call proof. On first success
the [cost](../theories/Palladium/SequentialRetryRuns.v) is unchanged.
On error it is the sum of both attempts plus one cleanup step.

* [RetryBinding.v](../theories/Palladium/RetryBinding.v) implements
  the shared [Iris retry binding](../theories/Iris/RetryCall.v).
  [RetryDispatch.v](../theories/Palladium/RetryDispatch.v) lends
  the callable and positional arguments to each attempt.
* [RetryStackRuns.v](../theories/Palladium/RetryStackRuns.v) proves
  that completed stack executions coincide with the shared
  [two-attempt relation](../theories/Runtime/RetryOnce.v).
* [RetryGraph.v](../theories/Palladium/RetryGraph.v) uses
  [GraphDispatch.v](../theories/Palladium/GraphDispatch.v) to
  prove safety from an initialized heap, accounting for the pending
  exception reference and every aliased input.
* [RetryProjection.v](../theories/Palladium/RetryProjection.v)
  transports that proof across a change of world. Both a completed
  call and the cleanup must project to permitted public transitions
  and reestablish the private invariant. The concrete cleanup must
  also support progress whenever the public one can run.

### Passing a caught exception to a callback

[RelayHandler.v](../theories/Palladium/RelayHandler.v) checks a
different way to recover. Assume the three callables are already
evaluated and the handler catches every exceptional exit.

```python
try:
    return outer(thunk)
except BaseException as error:
    return handle(error)
```

If the descriptor raises 7, it has already changed `target` to Echo.
The handler receives 7 as an ordinary positional argument and runs with
a clear pending indicator. These choices of `handle` exercise the
same [lowered frames](../theories/Palladium/RelayBinding.v).

| Handler | Action on the error path | Outcome |
| --- | --- | --- |
| Echo | Return the argument | Owned identity 7 |
| `outer` | Look up the changed `target` and call Echo | Owned identity 7 |
| Relay | Try to invoke 7 with no arguments | The registry rejects the call and raises its reserved exception 7 |

The [safety and execution proofs](../theories/Palladium/RelayHandleSafety.v)
account for every live enclosing slot. For example, `prior_scope`
has two outer references to 7 and an empty local slot. Catching 7
transfers the pending root into a new handled slot. The handler gets
another root for its argument. Both go away on exit, leaving the
enclosing references and the independent returned or pending root
intact. The handler never runs on initial success.

* [HandlerControl.v](../theories/Palladium/HandlerControl.v)
  indexes the active machine by its handled stack. It saves and
  restores that stack with two steps on the error path. A handler
  can itself raise, including a replacement exception. The
  [exact trace decomposition](../theories/Palladium/HandlerRuns.v)
  proves that this second exit goes straight back to the caller.
* [HandlerAssets.v](../theories/Palladium/HandlerAssets.v) reuses the
  [exception stack](../theories/Iris/ExceptionStack.v) and its linear
  frame ticket. [HandlerWP.v](../theories/Palladium/HandlerWP.v)
  composes the two call proofs and [HandlerSafety.v](../theories/Palladium/HandlerSafety.v)
  initializes all enclosing roots from the object graph.
* [HandlerProjection.v](../theories/Palladium/HandlerProjection.v)
  lets the runtime keep private state across the exception boundary.
  Its invariant has to hold before entering the handler.

This host operation assumes balanced lexical scopes and logical root
release. Exception matching, traceback updates, chained exceptions
and effectful finalization on slot disposal need further rules.

For the corresponding generated C callback, see
[RelayException.v](../examples/c_functions/RelayException.v).
It keeps the enclosing exception roots live through the handler
and covers a handler that raises a replacement.

### Calling a context manager

Consider `with manager as value: return body(value)`.
[ManagerControl.v](../theories/Palladium/ManagerControl.v) starts with
an evaluated manager. It binds `__enter__`, then `__exit__`, and
keeps that second callable across the entry call and the body.
Replacing its class attribute during either call has no effect on
which callable receives the exit arguments. A descriptor can still
change the class during the *first lookup*, before the exit is saved.

| Outcome | Next operation |
| --- | --- |
| Lookup or entry raises | Release any outstanding temporaries and propagate the exception. Skip the body and exit call. |
| Body returns `a` | Invoke the saved exit with three `None` arguments. On success ignore its reply and keep `Completed a`. |
| Body raises `e` | Pass its class, value and traceback. Test a successful reply while handling `e`. A true verdict gives `Suppressed`, and a false one restores `e`. |
| Exit or the truth test raises | Propagate the replacement exception. |

A caller of this primitive distinguishes suppression from a normal
return so it can resume after the block. Seven jobs supply method
binding, temporary release, entry, the block, exit, the truth test and
restoration. [Phases.v](../theories/Palladium/Phases.v) runs one job at
a time. A separate transition routes each answer while preserving the
entire state. [PhaseWP.v](../theories/Palladium/PhaseWP.v) and
[PhaseRuns.v](../theories/Palladium/PhaseRuns.v) prove the corresponding
Iris step rule and exact step count.

* [ManagerWP.v](../theories/Palladium/ManagerWP.v) derives the
  [Iris contract](../theories/Iris/ContextManager.v) from the seven
  individual contracts. These can overapproximate completed effects.
* For [jobs with exact effects](../theories/Palladium/ManagerJobs.v),
  [ManagerLeave.v](../theories/Palladium/ManagerLeave.v) handles the
  four combinations of block and exit outcomes.
  [ManagerRuns.v](../theories/Palladium/ManagerRuns.v) proves that the
  completed executions coincide with
  [`with_context`](../theories/Runtime/ContextManager.v), including
  the final world and pending exception. This equivalence allows
  divergence.

#### Running entry, body and exit on the shared stack

[ManagerStack.v](../theories/Palladium/ManagerStack.v) dispatches all
three callables. It takes the block as a unary callable and assumes
its identity is live whenever needed. A method obtained by binding
already has its receiver, so the entry call supplies no additional
arguments. The [exit setup step](../theories/Palladium/PrimitiveJob.v)
reads the post-body world and clears the indicator before dispatching
the saved method. [ManagerStackRuns.v](../theories/Palladium/ManagerStackRuns.v)
specializes the exact correspondence to this setup and the nested
stack executions.

[ManagerAssets.v](../theories/Palladium/ManagerAssets.v) transfers
a pending exception to a fresh handled slot. Its private pop ticket
stays outside the call. Each position in the argument triple has
its own loan, including three references to the same `None` object.
[ManagerExit.v](../theories/Palladium/ManagerExit.v) dispatches with
the new scope. [ManagerCalls.v](../theories/Palladium/ManagerCalls.v)
recovers the loans on both outcomes. The handled slot remains
occupied through truth testing. [ManagerCleanup.v](../theories/Palladium/ManagerCleanup.v)
pops that slot and either transfers its root back to the pending
indicator or releases it. A replacement has its own pending root
even if it denotes the original exception.

[ManagerLink.v](../theories/Palladium/ManagerLink.v) links the protocol
from the stack contracts and separate proofs of lookup and truth
conversion. For [direct class entries](../theories/Palladium/ManagerSimple.v)
and truth tests that leave the world unchanged,
[ManagerSimpleWP.v](../theories/Palladium/ManagerSimpleWP.v) discharges
both proofs. A getter that binds an ordinary method or a truth test
that mutates the world needs its own evidence.
[ManagerSafety.v](../theories/Palladium/ManagerSafety.v) starts the
machine from a closed heap. On completion the final roots cover
the caller's retained objects, the prior handled slots, and any
result or pending exception. Suppression exports neither a result
nor an exception. The profile uses logical root release and allows
deferred collection. It gives no guarantee of immediate finalization.

[ManagerProjection.v](../theories/Palladium/ManagerProjection.v)
extends the method table and truth service with a binding's private
state. [ManagerSimulation.v](../theories/Palladium/ManagerSimulation.v)
transfers completed runs by projecting nested calls in their respective
handler scopes. [ManagerPublic.v](../theories/Palladium/ManagerPublic.v)
hides the representation at the Iris contract boundary. This is how
the [generated C version](compiled-callbacks.md#returning-from-a-manager)
reuses the public result and exception contract.

#### Replacing the exit in a getter

[`verified_manager`](../theories/Palladium/ManagerWitness.v) runs entry
and exit as Python frames. The class stores callable objects which
already have what they need. The following sketch shows their bodies.

```python
def enter():
    return manager.field

def leave(cls, value, trace):
    return respond(value)

with manager as value:
    return body(value)
```

[ManagerHeap.v](../theories/Palladium/ManagerHeap.v) gives the manager
identity 2 and the original exit identity 5. Reading `field` installs
a non-callable replacement 14, even on the path where the getter
raises. The saved reference is enough to keep 5 live. After this edit
no other object points to 5, so `old_exit_sweep` shows that a sweep
keeps 5 exactly when it has a root.

[ManagerMethod.v](../theories/Palladium/ManagerMethod.v) resolves
successful unary calls to the native Echo. A rejected call raises the
error for the current handler scope. On an exceptional exit, the body
error becomes the middle argument and the active handled exception.
Outside the call the original handler slots include another reference
to that same error.

| Case when the getter succeeds | First activation | Reuse with the class already changed |
| --- | --- | --- |
| `BodyReturns` | Completed with the same receiver 2 | Raised 13 |
| `ExitRejects` | Raised 13 after a successful body | Raised 13 |
| `ExitSuppresses` | Suppressed | Raised 17 |
| `ExitPropagates` | Restored 13 | Raised 17 |
| `ExitReplaces` | Replaced 13 with 17 | Raised 17 |
| `TruthRejects` | Truth test raised 16 | Raised 17 |

If the getter raises, all six cases finish with 11 before the body or
exit can run. [ManagerMethodTyping.v](../theories/Palladium/ManagerMethodTyping.v)
proves the getter's field update under the saved roots and checks the
exit frame from its syntax. [ManagerMethodSafety.v](../theories/Palladium/ManagerMethodSafety.v)
links these proofs for every handler stack. The [step proofs](../theories/Palladium/ManagerMethodSteps.v)
determine the outcomes of the actual nested calls.
[ManagerMethodEffects.v](../theories/Palladium/ManagerMethodEffects.v)
and [ManagerOutcome.v](../theories/Palladium/ManagerOutcome.v)
apply the [prefix rules](../theories/Palladium/ManagerTrace.v)
to recover the table from those calls. For every row and starting
state the proof gives both a completed run and safety for all runs.
[`compiled_manager_verified`](../examples/c_functions/ManagerVerification.v)
establishes the same table with generated C callbacks and adds an
exact account of the references those callbacks incremented.

[The native check](../examples/c_functions/check_c_functions.py)
uses callable instances and the generated library's Echo. It forces
collection after the class edit, checks the saved method's identity
and `sys.exception()`, and exercises reuse under the changed class.

#### Checking the manager expression

Compare two uses of the [same getter](#replacing-the-exit-in-a-getter).

```python
def direct(x, body):
    with x as x:
        return body(x)

def field(x, body):
    with x.field as x:
        return body(x)
```

In `direct`, the entry method reads the field after the machine
has saved exit 5. In `field`, the first field read runs **before**
lookup of either method. If the getter raises, its class mutation
persists and neither method runs. If it returns, the machine saves
replacement 14. The subsequent entry reads the field again.

For the successful Echo body the two calls both produce object 2
before cleanup. Exit 5 allows that return. Calling 14 raises 13,
so the return is abandoned. [WithSafety.v](../theories/Palladium/WithSafety.v)
proves the result for each initial world and manager case.
`return_abandoned` checks the header, saved exit, body answer and
replacement error separately. The [native test](../examples/c_functions/check_c_functions.py)
checks both getter timings and the class edit after an exception.
It also drops the caller's own reference, collects cycles and verifies
that an abandoned return did not pin the receiver.

[WithSource.v](../theories/Palladium/WithSource.v) combines a named
operand, a target and the enclosing function's ordinary `Return`.
[WithCheck.v](../theories/Palladium/WithCheck.v) reuses local-block
lowering. The manager must be an object. The suite checker retains
the scalar or object sort, and `object_with` selects the object case
for this calling convention. A scalar computation inside either
expression can still be boxed explicitly. In
[WithExamples.v](../theories/Palladium/WithExamples.v) the body
call loads the callable from slot 2 and its argument from slot 0,
the new binding of `x`. The proof works for any entered identity,
even when it differs from the input.

* [InlineExpression.v](../theories/Palladium/InlineExpression.v)
  starts each expression on the shared stack. Nested calls still
  dispatch through its installed participants. The `returns_from`
  premise requires a completed expression to hand its result to
  this stack. Both an ordinary expression frame and a local block's
  final expression satisfy the premise. A block initializer needs
  to save its answer and continue into the next expression. [ChainJob.v](../theories/Palladium/ChainJob.v)
  passes the successful manager to the protocol.
  [WithProgram.v](../theories/Palladium/WithProgram.v) proves that
  completed runs of this composition agree with named evaluation
  and `with_context` in both directions.
* [InlineWP.v](../theories/Palladium/InlineWP.v) lends the pool and
  surrounding locals to the expression. [WithTyping.v](../theories/Palladium/WithTyping.v)
  requires suite services only in worlds reached after both the
  header and entry succeed. [WithLink.v](../theories/Palladium/WithLink.v)
  combines them with the installed lookup, call and truth protocols.
* [WithWP.v](../theories/Palladium/WithWP.v) keeps the local and
  return slots through exit. [WithTransfer.v](../theories/Palladium/WithTransfer.v)
  proves an Iris equivalence accounting for each occurrence. On
  the rejected return the two closing slots both denote 2. The
  caller's independent input root survives. This profile uses
  logical releases without finalizer callbacks.
* [WithEffects.v](../theories/Palladium/WithEffects.v) derives the
  outcomes from evaluation order. [WithClient.v](../theories/Palladium/WithClient.v)
  supplies the getter's ownership proof and the recursive call link.
  [ScopedCompletion.v](../theories/Palladium/ScopedCompletion.v)
  initializes one graph with the caller's enclosing handler slots
  and checks liveness on every normal and exceptional completion.

[WithProjection.v](../theories/Palladium/WithProjection.v) transfers
these requirements to a runtime with private state. Entry can
mutate that state. The suite gets the world that actually resulted
from entry. The caller recovers the public postcondition on either
outcome. The [generated C instance](compiled-callbacks.md#reading-the-field-before-entry)
runs both headers, the suite and the saved Python methods on the same
stack as Echo. It retains the native history across exceptions.

#### When a suppressed exception resumes execution

The body of each block tries to return. Only suppression can reach
the second block.

```python
with manager as value:
    return body(value)
with manager as value:
    return body(value)
```

[AfterSuppression.v](../theories/Palladium/AfterSuppression.v)
passes the full world after the first cleanup to the second activation.
Here the manager expression denotes the same pre-evaluated object in
both positions. [SuppressionWP.v](../theories/Palladium/SuppressionWP.v)
takes a root per position. If the second block is skipped, its root
is returned unused.

In the suppressing case the first call handles 13. Execution resumes
with the original outer handler slots and the class edit intact. The
second activation therefore binds replacement 14 and fails with 17.
[SuppressionResult.v](../theories/Palladium/SuppressionResult.v)
proves this path and the early exits. [SuppressionSafety.v](../theories/Palladium/SuppressionSafety.v)
uses [the graph rule](../theories/Palladium/SuppressionGraph.v)
to prove safety for every run and gives a completed run for each case.
The rule allocates the graph and handler resources once, even when
the manager inputs, output and caller all refer to the same object.

[SuppressionClient.v](../theories/Palladium/SuppressionClient.v)
derives the exact two-block result using only the public contract.
Its two jobs can use different implementations of the same contract.
[The generated version](compiled-callbacks.md#returning-from-a-manager)
uses this proof unchanged with the C state hidden.

#### Following a rebound local through suppression

A caught exception can tell you *why* a suite stopped without telling
you which assignment succeeded. [ShadowProgram.v](../theories/Palladium/ShadowProgram.v)
checks a named program with two assignments to the same local.

```python
def nested(manager, x, echo):
    with manager as x:
        with manager as x:
            return echo(x)
        return x
    return echo(x)
```

The first entry reads a descriptor which replaces the class's exit
method. The outer scope already saved the original exit. The inner
scope captures the replacement, a noncallable object. If its entry
succeeds, the first `echo(x)` finishes and calling the replacement
raises. The original exit calls Echo on the exception and suppresses
it. The final `echo(x)` uses the current assignment.

| Execution | Last value of `x` | Result |
| --- | --- | --- |
| Both entries succeed, inner exit fails | Field 6 | Returns 6 |
| Inner entry fails | Manager 2 | Returns 2 |
| Outer entry fails | Original argument 12 | Raises 11 |

[ShadowResult.v](../theories/Palladium/ShadowResult.v) distinguishes the first
two rows even when both inner errors have identity 13.
[ShadowLink.v](../theories/Palladium/ShadowLink.v) discharges the call
obligations using Python frames and the abstract native Echo.
[ShadowProof.v](../theories/Palladium/ShadowProof.v) proves a completed run
and safety of every run. It checks the entire returned local vector,
the result or pending exception, code and enclosing handler roots.
The [native test](../examples/c_functions/check_c_functions.py) checks
the branches with a C Echo, including the current exception in the
saved exit and the restored exception in the caller.

[Statements.v](../theories/Palladium/Statements.v) pairs each completion
with its updated locals. The [checker](../theories/Palladium/StatementCheck.v)
lowers both suites and checks all expression result sorts. Each suite
attempts to return an object. Only suppression reaches the code after a
`with`. An inner assignment writes back to the nearest earlier slot of
the same name, including on exceptional completion. A new name is available
within that scope's suite and its continuation. An enclosing continuation
cannot use it unless it already has a slot. This excludes some programs
where a new name would always be assigned at runtime.

[StatementSlots.v](../theories/Palladium/StatementSlots.v) accounts for
each root even if the old and new values alias. The proof keeps the
overwritten root until writeback and uses logical releases. It assumes
no observable finalizer callbacks from releasing those slots.
[StatementRuns.v](../theories/Palladium/StatementRuns.v) proves exact
agreement on completed runs with the named program.
[StatementLink.v](../theories/Palladium/StatementLink.v) and
[StatementGraph.v](../theories/Palladium/StatementGraph.v) add the
ownership and safety obligations for reachable operations.

#### Calling from a bare exception handler

The **pending indicator** records an exception being propagated. The
**handler stack** records what `sys.exception()` can see. A callback
in an `except` suite starts with the indicator clear and the caught
object in the top handler slot.

```python
def rescue(manager, x, echo, retry):
    try:
        with manager as x:
            return echo(x)
        return x
    except:
        return retry(x)
```

[RescueProgram.v](../theories/Palladium/RescueProgram.v) checks this
program with initial `x` equal to object 13. If entry raises 13 before
assignment, the retry receives that same identity. If entry returns
field 6 and exit raises 13, the retry receives 6.
[RescueResult.v](../theories/Palladium/RescueResult.v) follows the
chosen handler and the call in the world left by the failed suite.

* With Echo as `retry`, returning the caught object leaves a new,
  independent root to 13 and a clear pending indicator.
* A failing retry can raise 17 while 13 is active. The pending root
  to 17 survives popping the handler, even though the enclosing
  handler also refers to 17.
* Normal completion skips the retry, including when it would raise.

[StatementRecovery.v](../theories/Palladium/StatementRecovery.v)
gives the two handler transitions. Entry checks the pending identity
and clears it. The stack index then selects the services visible to
the handler's calls. Leaving checks the new indicator and restores
the previous stack. [StatementRecoveryWP.v](../theories/Palladium/StatementRecoveryWP.v)
moves a root into the handled slot on entry and retains the one-use
permission needed to pop it on either outcome.
[StatementTyping.v](../theories/Palladium/StatementTyping.v) applies
this rule recursively. The handler gets the actual locals and world
after failure. A new exception escapes to the next enclosing handler.

[RescueProof.v](../theories/Palladium/RescueProof.v) proves exact
completion and all-run safety on the abstract stack. The
[native fixture](../examples/c_functions/check_c_functions.py) also
checks the observed C calls, exception reuse and handler restoration
on CPython. This fragment handles bare `except` suites that return or
raise. The following [typed handler rules](#checking-except-clauses)
add matching. They leave the clearing of an `except ... as name`
binding open.

#### Returning through finally

A cleanup gets the latest locals even when the protected suite
raised. For example, a failed exit can leave `x` bound to a field
whose value the body has already returned.

```python
def discard_answer(manager, x, echo, retry):
    try:
        with manager as x:
            return echo(x)
        return x
    finally:
        retry(x)
```

[FinallyProgram.v](../theories/Palladium/FinallyProgram.v) checks
three versions of the cleanup. `Stmt.Run` evaluates one object-valued
expression for its effects. `Stmt.Exit` accepts a suite which itself
returns or raises. Both lower to `Stmt.Ensure` with a policy for
normal completion. An exception escaping either cleanup wins.

| Cleanup | If the protected suite raised 13 and `x` is 6 |
| --- | --- |
| `retry(x)` with Echo | Drops the answer 6 and restores pending 13 |
| `return retry(echo)` with Echo | Suppresses 13 and returns callable 8 |
| `return retry(echo)` with a rejecting callee | Replaces 13 by pending 17 |
| Catch that rejection inside cleanup and `return echo(x)` | Restores the outer handler and returns 6 with a clear indicator |

[StatementFinally.v](../theories/Palladium/StatementFinally.v)
separates saving the exit, running cleanup and committing the chosen
result. A suspended exception is visible to cleanup as the active
handler. The pending indicator is clear, so a nested call can set it
again. A suspended return instead keeps a root to the answer and
leaves the existing handler in place.

[StatementFinallyWP.v](../theories/Palladium/StatementFinallyWP.v)
keeps the saved ownership and any permission to pop the handler
outside cleanup. The `choose_roots` proof covers aliases. For example,
a cleanup can return the very exception it is handling. Discarding
that return releases one root, leaving the exception available for
propagation. The model uses logical releases with no finalizer effects
at this point.

[FinallyResult.v](../theories/Palladium/FinallyResult.v) calculates
the exits from the call relation. [FinallyProof.v](../theories/Palladium/FinallyProof.v)
proves completion and all-run safety. The [generated C version](compiled-callbacks.md#calling-from-finally)
also records the native calls made on the way to the final answer.

#### Bare raise

```python
try:
    with manager as x:
        return echo(x)
    return x
except:
    try:
        return retry(x)
    finally:
        raise
```

The cleanup in [RaiseProgram.v](../theories/Palladium/RaiseProgram.v)
always re-raises the exception **active at cleanup time**. If the
body raised 13 and the retry returns 13, the return is discarded
and 13 becomes pending. If the retry raises 17, the same instruction
propagates 17. [RaiseResult.v](../theories/Palladium/RaiseResult.v)
derives both outcomes, including the updates to `x`. The [generated
C proof](compiled-callbacks.md#calling-from-finally) also preserves the
record of completed calls.

[StatementRaiseWP.v](../theories/Palladium/StatementRaiseWP.v)
uses [the handler resource](../theories/Iris/ExceptionStack.v) to
copy a root from the visible handler to the pending indicator. This
leaves the handled slot in place until control exits its scope.
[RaiseProof.v](../theories/Palladium/RaiseProof.v) also checks the
case where lookup passes through two empty slots and finds the
exception in an enclosing frame.

With **no active exception**, a bare `raise` requires an error service.
[StatementRaise.v](../theories/Palladium/StatementRaise.v) allows the
service to change the world. The example assigns a live, reserved
object 16 to the role of `RuntimeError`. This choice models the
identity and ownership of the error. It abstracts away construction,
message and traceback. The [native test](../examples/c_functions/check_c_functions.py)
checks the actual exception type and object identity across a fresh
C call and a second bare `raise`.

Use `evaluate_statement_with`, `statement_stack_with` and
`link_direct_statement_with` to supply a service. The binding must
make progress when needed and account for the pending root on every
allowed transition. The ordinary entry points supply no service.
They need evidence that every reached bare `raise` has a visible
handler. [StatementGraph.v](../theories/Palladium/StatementGraph.v)
can infer this inside `except`. It conservatively marks an unguarded
occurrence with `InactiveRaise`, even when dynamic evidence will
later suffice. [StatementServices.v](../theories/Palladium/StatementServices.v)
keeps the binding's progress evidence separate from projection of
completed calls.

#### Checking except clauses

```python
def select_handler(fail, probe, first, second, echo, x):
    try:
        return fail(x)
    except probe(first):
        return echo(x)
    except echo(second):
        return echo(second)
```

[CatchProgram.v](../theories/Palladium/CatchProgram.v) checks this
client. The first call either returns `x` or raises it. The guard
`probe(first)` runs only on failure, with the original exception
active and the pending indicator clear. It can call back into the
runtime and raise a new exception. A nonmatch continues with
`echo(second)` in the world after the first test.

| Outcome of the protected call and guards | Result |
| --- | --- |
| Body succeeds despite an invalid first target | Returns 13, skips both guards |
| Exact class or matching superclass in a tuple | Returns the caught object 13 |
| First class misses, second class matches | Returns the second target 30 |
| Empty tuple followed by a nonmatching class | Re-raises 13 |
| Matching class followed by an invalid member in one tuple | Raises 16 with context 13 |
| Nested tuple | Raises 16 with context 13 |
| Evaluating the first guard raises | Raises 17 with context 13 |

[CatchPattern.v](../theories/Palladium/CatchPattern.v) proves the
executable validator agrees with a class or a flat tuple of classes.
It checks every tuple member before dispatch. [CatchDecision.v](../theories/Palladium/CatchDecision.v)
then uses [the shared matching relation](../theories/Runtime/Errors.v).
A valid Python test satisfies that relation. The reverse implication
has a counterexample in [CatchHeap.v](../theories/Palladium/CatchHeap.v).
The C matcher can descend into a nested tuple that Python rejects.
An invalid target invokes the runtime's error service.

The [native test](../examples/c_functions/check_c_functions.py) uses
a metaclass to distinguish two operations on the pinned CPython build.
Normalizing `raise original` can call
`BodyError.__subclasscheck__(BodyError)` before the handler is active.
The test allows this normalization check and rejects a subclass
or instance hook during matching. The example starts its formal
matching proof with a normalized exception. It makes no claim that
other forms of raising or constructing an exception avoid hooks.

[CatchSource.v](../theories/Palladium/CatchSource.v) accepts a
protected statement and an ordered list of guards, each with a
statement suite. A bare fallback is optional and must be last.
The suites use the earlier statement fragment, including managers,
bare handlers and cleanup. [Nested suites](#nesting-typed-handlers)
extend this form recursively. The checker
rejects a scalar guard before execution. An object-valued guard
needs dynamic validation, even when its static sort is known.

* [CatchJobs.v](../theories/Palladium/CatchJobs.v), [CatchRuns.v](../theories/Palladium/CatchRuns.v)
  and [CatchStack.v](../theories/Palladium/CatchStack.v) prove that
  completed executions of the lowered code agree with the named
  program. Each guard is evaluated at most once.
* [CatchWP.v](../theories/Palladium/CatchWP.v) releases the temporary
  target root even on an invalid target. The rule assumes a logical
  release with no finalizer effects. [CatchTyping.v](../theories/Palladium/CatchTyping.v)
  requests runtime evidence for reached branches.
  [CatchLink.v](../theories/Palladium/CatchLink.v) uses the same
  mixed-stack rules as ordinary statements.
* [CatchTrace.v](../theories/Palladium/CatchTrace.v) separates failures
  of the expression and of validation. The raising operation owns
  any change to exception context. [StackFailure.v](../theories/Palladium/StackFailure.v)
  allows a failed call to update the graph.
  [CatchHeapWP.v](../theories/Palladium/CatchHeapWP.v) stores a link
  to 13 and creates an independent pending root for its replacement.
  This graph profile uses a reserved edge for `__context__`, with
  no Python attribute lookup. Both replacements begin unlinked.
  Breaking existing cycles and constructing tracebacks are outside
  this profile.
* [CatchResult.v](../theories/Palladium/CatchResult.v) identifies
  all eight outcomes. [CatchSafety.v](../theories/Palladium/CatchSafety.v)
  proves an actual completing execution and all-run safety for each.
  The `catch_raised` corollary checks the context edge in the
  resulting graph. These proofs use the abstract Echo entry.
* [CatchOverlay.v](../theories/Palladium/CatchOverlay.v) shows how
  to extend the exception view with a binding's private state.
  [CatchProjection.v](../theories/Palladium/CatchProjection.v)
  projects each completed call, target check and selected suite.
  [CatchServices.v](../theories/Palladium/CatchServices.v) transfers
  readiness in the other direction, with separate progress evidence
  for errors. The [generated C example](compiled-callbacks.md#calling-from-except-clauses)
  reuses the same program and public contract for all eight cases.

#### Taking the escaping exception

A caller can inspect a failed statement after all its handlers
have unwound. [CaptureReport.v](../theories/Palladium/CaptureReport.v)
uses the shared [indicator transfer](../theories/Iris/Reference.v)
and [field getter](../theories/Iris/ExceptionFields.v) contracts.
Taking the pending exception clears the indicator and transfers
its root. Reading a present field supplies another root, even if
the field points back to its owner.

[CaptureGraph.v](../theories/Palladium/CaptureGraph.v) allows
private state changes during a read. [CaptureStatement.v](../theories/Palladium/CaptureStatement.v)
keeps all surviving locals and the original result or exception.
[CatchReport.v](../theories/Palladium/CatchReport.v) applies the
rule to the eight cases above. A normal return skips the field
read. If neither guard matches, the caller owns 13 with no context.
If validation or a guard raises, the caller owns the replacement
and an independent reference to 13. The [generated C getter](compiled-callbacks.md#owning-the-context-after-a-handler)
uses the same post-handler graph.

#### Binding the caught exception

```python
def caught_local(fail, probe, target, use, cleanup, base, x):
    try:
        return fail(x)
    except probe(target) as err:
        try:
            return use(err)
        finally:
            cleanup(err)
    except probe(base) as err:
        try:
            raise
        finally:
            cleanup(err)
```

The [checked program](../theories/Palladium/CatchLocal.v) is given
an ordinary object `x`. The protected call raises object 13, which
appears nowhere in the initial local vector. Both guards run before
their own binding exists. Only the selected suite gets a new
slot for `err`. The caller and both guards keep their original slot
indices. Lowering shifts each caller slot by one inside the suite.

[CatchSlot.v](../theories/Palladium/CatchSlot.v) lowers an optional
name to a flag and proves that the local vector regains its original
length. The checker requires a fresh target. Python clears an
exception target on exit even when a parameter had that name.
This local vector has no unbound marker, so the checker rejects
that collision. Both clauses may use the same fresh name.
The [Iris rule](../theories/Palladium/CatchSlotWP.v) copies a root
from the handled stack. Clearing the slot releases its current
value, including any replacement from a nested manager. The
existing closure rule assumes no finalizer effects.

[CatchLocalTrace.v](../theories/Palladium/CatchLocalTrace.v) proves
the difference between the slot and the active exception. If
`use(err)` raises 17, the cleanup call sees 17 as active and
receives 13 as its argument. A cleanup failure can also replace
a successful return or a bare re-raise. [CatchLocalSafety.v](../theories/Palladium/CatchLocalSafety.v)
proves that all six cases clear `err` before completion. When
object 13 escapes, it has an independent result or pending root.
The [compiled variant](compiled-callbacks.md#an-exception-local-through-cleanup)
runs the same program with C Echo.

#### Keeping an exception after clearing its context link

[BoundReport.v](../theories/Palladium/BoundReport.v) follows the
same six paths with a caller that takes any pending exception,
reads its context and clears that field. In three cases, 17 has
replaced 13. The caller now owns both 17 and a reference to 13.
The original exception is absent from the input slots, the handler
stack, the pending indicator and every edge in the final graph.

[ClearAfter.v](../theories/Palladium/ClearAfter.v) uses the shared
`set_link_spec` with a null input. The [graph update](../theories/Palladium/ClearContext.v)
keeps the root multiset unchanged and assumes no immediate
finalizer on release. [ClearStatement.v](../theories/Palladium/ClearStatement.v)
frames the getter's result through that update. The [generated setter](compiled-callbacks.md#clearing-the-stored-context)
uses this same rule.

[ReportSweep.v](../theories/Palladium/ReportSweep.v) separately
instantiates exactly the roots of this caller. Before clearing,
the collector reaches 13 through 17. The getter's reference keeps
13 live through a sweep after clearing. Once that last reference
is released, the next sweep retires 13. This last conclusion
requires the stated absence of other owners and graph edges.

#### Nesting typed handlers

```python
def layered(fail, first, second, echo, x):
    try:
        return fail(x)
    except echo(first) as outer:
        try:
            try:
                return fail(outer)
            except echo(second) as inner:
                return echo(inner)
        finally:
            echo(outer)
```

The [worked example](../theories/Palladium/NestedCatchProgram.v)
also checks a second function with a bare `raise` in place of
`echo(outer)` in the cleanup. The first failure is 13. Its handler
calls `fail(outer)`, raising 17 with context 13. Each guard evaluates
its operand while its own exception is active. The second guard can
return a matching class, a base class, a matching tuple, an unrelated
class or an empty tuple.

| Second guard | Active in cleanup | With `echo(outer)` | With `raise` |
| --- | --- | --- | --- |
| Matches | 13 | Returns 17 | Raises 13 |
| Misses | 17 | Raises 17 | Raises 17 |

[The trace proof](../theories/Palladium/NestedCatchTrace.v) makes
the distinction explicit. The inner handler can return the exact
exception object as a normal value. When it finishes, the outer
exception becomes active again. A miss leaves 17 propagating through
cleanup. The local `outer` denotes 13 in both cases.
[The safety proof](../theories/Palladium/NestedCatchSafety.v) covers
both functions and all five guard values with the abstract Echo entry.
It proves completion and all-run safety on the initialized graph.
Both exception slots are gone on exit. The caller receives a result
root or a pending exception, and 17 still points to 13.

* [NestedCatch.v](../theories/Palladium/NestedCatch.v) checks a
  finite tree of statements and handler lists. A typed list can occur
  inside a protected body, a selected arm, a manager or cleanup.
  Exception targets must be fresh. The checker rejects a reference to
  `inner` after its handler, including in the surrounding cleanup.
  A cleanup that resumes the previous outcome is a single expression
  evaluated for effects. A cleanup that overrides it can be a suite.
* [NestedCatchRuns.v](../theories/Palladium/NestedCatchRuns.v) proves
  that completed jobs have exactly the source relation. It pushes
  the active exception once for a whole list, passing each guard's
  post-state to the next. [NestedCatchWP.v](../theories/Palladium/NestedCatchWP.v)
  checks service evidence only along reached paths.
  [NestedCatchStack.v](../theories/Palladium/NestedCatchStack.v)
  instantiates these rules for mixed calls and scoped resources.
* [NestedCatchLift.v](../theories/Palladium/NestedCatchLift.v)
  embeds the earlier single-list form. Lowering commutes with this
  translation, including rejection. The source relation, service
  requirements and generated jobs are preserved.
* [NestedCatchProjection.v](../theories/Palladium/NestedCatchProjection.v)
  projects each completed path and transfers the evidence needed for
  later operations. The latter requires progress for the binding's
  own error services. [NestedCatchServices.v](../theories/Palladium/NestedCatchServices.v)
  discharges those obligations from the supplied Iris protocols.
  The [generated Echo test](compiled-callbacks.md#nested-handlers-in-a-single-native-history)
  uses the same public readiness proof for both functions.

#### Writing a local inside a handler

```python
def write_local(fail, first, kind, transform, use, echo, current):
    try:
        return fail(current)
    except echo(first) as err:
        try:
            saved = echo(err)
            try:
                current = transform(saved)
                use(current)
                return echo(current)
            finally:
                del saved
        except echo(kind):
            return echo(current)
```

[AssignProgram.v](../theories/Palladium/AssignProgram.v) uses one
`Suite.Evaluate` operation for assignment and expression statements.
`Suite.Assign` stores an object. `Suite.Do` discards an ordinary
result. Either one propagates a failure with the world left by the
expression. The next statement runs only on success.

[StatementAssign.v](../theories/Palladium/StatementAssign.v)
resolves an existing name to a slot. Evaluation uses the previous
bindings. A successful write takes effect before any subsequent
callbacks. A new name gets a temporary slot scoped to the remaining
suite. The Python example spells out that lifetime with `del saved`.
General Python locals can survive the end of a suite. This checked
fragment rejects access to such a temporary outside its scope.
It has no independently lowered `del` or unbound-local sentinel.

The outer error has identity 13. The second failure, if any, is
17 with context 13. The [trace](../theories/Palladium/AssignTrace.v)
shows how execution reaches the second handler.

| Failure site | Final `current` | If the second guard matches | If it misses |
| --- | --- | --- | --- |
| `transform(saved)` | Original value | Returns the original value | Raises 17 |
| `use(current)` | 13 | Returns 13 | Raises 17 |
| Neither | 13 | Returns 13 without testing the guard | Returns 13 without testing the guard |

[AssignSafety.v](../theories/Palladium/AssignSafety.v) checks these
six paths with the original slot holding either 6 or 13. The
[ownership rule](../theories/Palladium/StatementAssignWP.v)
accounts for every occurrence of an identity, including when the
assigned object is already in that slot. Release is logical here,
without an immediate finalizer.

[AssignSweep.v](../theories/Palladium/AssignSweep.v) counts the roots
at suite exit. On normal return the output and the slot independently
own the same identity. Given exactly the stated roots, an initial 6
survives a failed right-hand side. Once 13 has replaced 6, even a
later unhandled exception leaves 6 collectible. The [native check](compiled-callbacks.md#reading-a-slot-after-a-callback-fails)
uses weak references after removing traceback roots.

The proof also covers callers retaining additional references.
[SuiteOwnership.v](../theories/Palladium/SuiteOwnership.v) exposes
the graph in the statement postcondition. Each slot, each handled
exception and the result or pending error contributes one reference.
The equivalence works in both directions, so a caller can recover
the runtime state for its next operation.

[AssignOwnership.v](../theories/Palladium/AssignOwnership.v)
applies this rule to the actual job. Its postcondition `slot_owned`
is shared with [the C binding](../examples/c_functions/WriteOwnership.v).
The logical sweep in `sweep_owned_slot` keeps the previous value
exactly when the slot still holds it or another root can reach it.
For example, an unrelated caller holding tuple 36 with elements 31
and 6 keeps 6 alive even after a successful overwrite. This sweep
is a separate graph update. The machine token still describes
the interpreter at statement exit.

#### When a temporary can be dropped

In the inner `try` above, imagine a frontend using three lexical
bindings before the return.

```python
saved = echo(err)
current = transform(saved)
ignored = use(current)
return echo(current)
```

The [lexical block](../theories/Palladium/StoredWrite.v) keeps
each binding until the block ends, including the earlier `current`.
The compact version adds one slot for `saved`, overwrites the original
`current` and calls `use` without storing its return. These choices
affect both local reads and the lifetime of references.

1. **Check the reads.** [StoredLocals.v](../theories/Palladium/StoredLocals.v)
   resolves the nearest slot. The frontend can suggest names to omit.
   An existing local still receives the write. A fresh omitted name
   stays out of the environment, so a later read fails the usual suite
   check. For example, omitting `saved` would invalidate the argument
   to `transform`. The checker requires each stored or discarded result
   to be an object. Inside the expression scalar operations remain
   available.
2. **Check the releases.** [StoredRelease.v](../theories/Palladium/StoredRelease.v)
   models a possible world change after evaluating a right-hand side,
   before the next call, and when removing a temporary on either exit.
   The binding keeps the pending status across release. A separate proof
   must cover every displaced or discarded identity with an independent
   caller root, and show that releasing such aliases leaves the public
   world unchanged. A proof of the reads alone gives no such guarantee.
3. **Compare the observations.** [StoredBlock.v](../theories/Palladium/StoredBlock.v)
   relates the two local environments for the semantics with silent
   releases. [StoredExecution.v](../theories/Palladium/StoredExecution.v)
   adds release effects under the lifetime conditions.
   [ExpressionObservations.v](../theories/Palladium/ExpressionObservations.v)
   keeps progress on every path separate from assertions about completed
   paths. A callback that can get stuck cannot establish a universal
   claim just because it has one successful run.

[StoredCoverage.v](../theories/Palladium/StoredCoverage.v) proves
that releasing a covered list of duplicates preserves which identities
are reachable, the result of a sweep, finalizer readiness and the weak
callbacks selected at collection. Multiplicities can change. A program
that observes reference counts would need a different argument.
[StoredBinding.v](../theories/Palladium/StoredBinding.v) keeps the
caller's separate roots throughout the job.

For the example, protecting 13 and the original `current` suffices.
One pin covers both if they alias. In the negative case only 13 is
protected and the original slot contains 6. A modeled last-owner
cleanup for 6 sets the context of exception 17 to 13. The unprotected
rewrite can now leave a different world even when every call returns
successfully. The structural checker still accepts the syntax.
`insufficient_pins` proves the lifetime condition fails.

[StoredPaths.v](../theories/Palladium/StoredPaths.v) and
[StoredSafety.v](../theories/Palladium/StoredSafety.v) give the
paired routes, the exact answer, and the safety proof with the old
exception still active. The [same proof for generated Echo](compiled-callbacks.md#reusing-a-slot-while-an-exception-is-active)
tracks an actual C call and tests the observable cleanup order.

#### Choosing a slot layout

[StoredSelect.v](../theories/Palladium/StoredSelect.v) makes the
choice for one invocation. `select_storage` checks the original
lexical routine first. If it passes, a bad omission hint, an unknown
return identity or a missing caller root can all lead to
`KeepLexical`. This path requires no alias or cleanup proof.
`StoreSlots` carries the checked suite. Its proof needs two facts.

* A [forwarding summary](../theories/Palladium/StoredForward.v)
  describes successful results by callable identity and arity.
  `Argument i` identifies one of the evaluated arguments.
  `NoSuccess` excludes normal return. Both allow mutations and
  exceptions. This simple summary must hold in every world.
  The checker follows the operand stack, including nested calls.
  It does not identify a callee by a source name.
* [StoredScan.v](../theories/Palladium/StoredScan.v) checks that
  existing owners protect the identities needed at each release.
  The runtime must also justify silent release of covered references.
  [StoredSelectWP.v](../theories/Palladium/StoredSelectWP.v) uses
  those owners while executing the selected suite. Progress still
  comes from the implementation proof.

A caller can ask [`prepare_slots`](../theories/Palladium/StoredPlan.v)
which references it needs. The [computed list](../theories/Palladium/StoredRequirements.v)
has no duplicates. For a given summary and layout, the checker accepts
exactly the pin sets containing that list. This proves minimality for
this check. It neither creates extra references nor rules out a
different safety proof.

In the [write example](../theories/Palladium/StoredChoices.v), Echo
returns its argument and the other callback can only raise. Assume
`err` is 13 and `current` starts as 6.

| Execution path | Caller roots required for compact slots |
| --- | --- |
| `transform` must raise before assignment | 13 |
| `use` must raise after assignment | 6 and 13 |
| Both calls are Echo | 6 and 13 |
| `current` also starts as 13, on any path | 13 |

In the first row the failed assignment leaves the old 6 in place.
The second row has already released 6 before the call to `use`.
The [generated C proof](compiled-callbacks.md#reusing-a-slot-while-an-exception-is-active)
uses the computed requirements in the same handler.

#### A getter changes the next call

Here the caller ignores both results of
[the expression with an effectful getter](#an-object-on-the-operand-stack).

```python
def twice(pick, obj, use):
    left = pick(obj.field, use(obj.field))
    right = pick(obj.field, use(obj.field))
    return obj
```

An implementation might discard each result immediately.
[OperandReentry.v](../theories/Palladium/OperandReentry.v)
shows why the first discard can change a normal return into an
exception. With the getter installed and `use` bound to Echo,
the [first call history](compiled-callbacks.md#holding-an-earlier-argument)
records Echo retaining 14 and then 13. The result is 14. Its last
owner can trigger a cleanup that restores the descriptor with a
failing getter. Then the second statement raises 7. The lexical
version keeps `left` alive, reads 13 again and returns `obj`.
This counterexample uses an explicit release relation. It permits
that cleanup without prescribing how a runtime implements finalizers.

[StoredEffects.v](../theories/Palladium/StoredEffects.v) lets a
summary return both an identity and the state for the next step.
[StoredPrediction.v](../theories/Palladium/StoredPrediction.v)
threads that state through operand evaluation and later assignments.
An abstract state must describe the entry world and each successful
operation must reestablish the relation in its actual exit world.
`Unknown` requests the lexical fallback. `Impossible` excludes
successful completion of this expression. Neither label asserts
that evaluation terminates.

[OperandPreview.v](../theories/Palladium/OperandPreview.v) proves
the same prediction for each direct attribute read and its compiled
request to the descriptor service. It also rejects a rule that freezes
the behavior of `pick` when loaded. That rule would predict 13 instead
of 14 and omit the pin on 14.
[OperandLayout.v](../theories/Palladium/OperandLayout.v) proves
the following requirements for discarding both results.

| Entry state and callback | Caller roots needed for this layout |
| --- | --- |
| Getter installed and `use` is Echo | 14 and 13 |
| Getter already replaced and `use` is Echo | 13 |
| Failing getter or `use` cannot succeed | None |

These are additional roots needed for the two discards. Input loans
and suspended operands still have their usual lifetimes. With only 13
pinned in the first row, the verified choice keeps the lexical code.
For either choice, `twice_equivalent` covers both possible outcomes
and universal observations under the stated release contract.

[StoredProjection.v](../theories/Palladium/StoredProjection.v)
transfers these predictions through a projection from a larger
runtime world. Each completed call must preserve the private
invariant and project to an allowed public outcome. The same
obligation applies to operations used by the profile.
[OperandProjected.v](../theories/Palladium/OperandProjected.v)
routes field reads to the registered service through the actual
dispatcher. [FlowReturn.v](../theories/Palladium/FlowReturn.v)
packages any checked object-valued expression as a function.
[OperandPair.v](../theories/Palladium/OperandPair.v) uses that rule
to relate the two lexical expressions to sequential calls, passing
the complete exit world of the first to the second. The
[mixed proof and native test](compiled-callbacks.md#reinstalling-a-getter)
show how premature cleanup changes the generated Echo history.

#### Retaining locals through later calls

Suppose the first call returns the unlinked descriptor 14. Each of
the next `n` calls returns the same object 13. A final call raises 7.
Can a collector reclaim 14 while the frame still holds its locals?

[HeldCalls.v](../theories/Palladium/HeldCalls.v) executes a finite
list of requests with already evaluated callable and argument
identities. Each request runs on the shared stack. A routing step
saves successful results, stops on the first exception and leaves
the earlier results in the frame. `Held.job_exact` relates complete
executions in both directions to the sequence of call effects.
[HeldSample.v](../theories/Palladium/HeldSample.v) instantiates
that relation for the getter and connects the two-expression block
above to a single job.

[HeldWP.v](../theories/Palladium/HeldWP.v) retains one owned
reference per success. [HeldGraph.v](../theories/Palladium/HeldGraph.v)
starts with one pin per distinct input identity and creates separate
loans for repeated occurrences. On failure, the frame keeps the
designated return input and the exception indicator owns its own
root. `held_graph_safe` establishes safety and preservation of these
objects by any tracing sweep with a ledger covering this inventory.

[HeldLiveness.v](../theories/Palladium/HeldLiveness.v) answers the
question for every `n`. In this heap, the first saved result alone
keeps 14 reachable. Removing that one root permits collection even
with all `n` aliases, input loans and the pending exception intact.
The observation ends before unwinding the frame. See the
[generated Echo proof and native checks](compiled-callbacks.md#locals-after-a-late-failure).

#### Planning calls from a lexical block

```python
def many(run, pick, obj, use, reject):
    saved = run(pick, obj, use)
    saved_ = run(pick, obj, use)
    saved__ = run(pick, obj, reject)
    return obj
```

[HeldSource.v](../theories/Palladium/HeldSource.v) builds this
block for any finite list of choices between `use` and `reject`.
Here `run` evaluates `pick(obj.field, use(obj.field))`. That function
can still run arbitrary callbacks. The outer block can prepare its
requests up front because each operand is a reference it already holds.

[HeldLower.v](../theories/Palladium/HeldLower.v) checks the arity
and formal names. It captures locals, constants and literal names,
then dispatches each captured callee in the world left by the
previous call. A global read, attribute read or nested call in an
operand needs the ordinary evaluator. Without further evidence,
the same applies when a later expression reads an assigned name. For example, after
`use = use(obj)`, the next `use(obj)` might try to call `obj`.
`Masked.observed` proves this exception for Echo. `Masked.stale`
shows that using the original `use` twice would return successfully.

[HeldShape.v](../theories/Palladium/HeldShape.v) proves every
accepted plan passes the ordinary block compiler.
[HeldOrigins.v](../theories/Palladium/HeldOrigins.v) locates its
roots among the arguments and code tables.
[HeldFrame.v](../theories/Palladium/HeldFrame.v) uses those roots
for the Iris proof, including unused inputs. It also relates the
block participant to the job on the same stack, so recursive calls
use the same registry on each side.

[HeldObservation.v](../theories/Palladium/HeldObservation.v)
keeps two questions separate. `Possible` needs a completed execution.
`Required` checks the postcondition on all completions and demands a
possible answer at every reachable request. `MissingSuffix` in
[HeldSource.v](../theories/Palladium/HeldSource.v) exhibits a branch
with no answer even though one execution completes and every completed
execution has the expected result. These checks concern the call
relation. Machine safety is a separate `NotStuck` proof.

[HeldRefinement.v](../theories/Palladium/HeldRefinement.v) transfers
both observations through a private-state extension. At each reachable
call every private result must project to a public result, and every
public result must have a private witness. The
[generated C proof](compiled-callbacks.md#checking-the-source-caller)
discharges both obligations with a finite stack-space bound.

#### Learning a result identity

```python
def overwrite_callee(use, obj):
    use = use(obj)
    saved = use(obj)
    return obj
```

Here the first result becomes a callee. If `use` starts as Echo,
the first successful call establishes `use is obj`. The second
dispatch now has a known identity even though it can still fail.

`CallPlan.prepare` accepts candidate argument positions for successful
results. [HeldForecast.v](../theories/Palladium/HeldForecast.v) uses
the same callable and arity table as the storage checker. The proof
obligation `CallPlan.faithful` requires that actual successful calls
preserve the world invariant and return the predicted identity.
An absent rule or invalid position leaves the assigned name unknown.
`CallPlan.lower` uses the empty profile. Both versions keep every
invocation, effect, owned result and exception exit.

[HeldAliases.v](../theories/Palladium/HeldAliases.v) proves the
unary Echo rule and rejects a prediction of its missing second
argument. It also shows a limit of a fixed rule. Picker 22 called
with `[13, 2]` returns 2 before the class edit and 13 afterward.
No fixed argument position is sound across those worlds. A caller
can instead use [state-dependent predictions](#a-getter-changes-the-next-call)
or retain dynamic lookup. See the [generated C cases](compiled-callbacks.md#calling-the-returned-object).

#### Rebinding a caught name

```python
def rebound_local(fail, kind, manager, echo):
    try:
        return fail(manager)
    except kind as err:
        try:
            with manager as err:
                raise
            return echo(err)
        finally:
            echo(err)
```

The [checked body](../theories/Palladium/ReboundProgram.v) starts
with four input locals. The handler adds a fifth slot for the
exception 13. Entering the manager writes 6 to a new slot for the
same name. The [manager methods](../theories/Palladium/ReboundEffects.v)
are Python callables stored directly on the class. Each method calls
Echo, once with 6 at entry and once with the exception during exit.

The bare `raise` reads 13 from the active handler. The manager writes
6 back to the fifth slot on both paths, even when propagation skips
the return. [ReboundTrace.v](../theories/Palladium/ReboundTrace.v)
proves that cleanup receives 6 in either case. The handler then
clears the fifth slot. [ReboundSafety.v](../theories/Palladium/ReboundSafety.v)
gives an execution and Iris safety from the initialized graph, with
all four original inputs live. Suppression returns a new root for 6.
Propagation leaves 13 pending. The initial failure and the truth
of the exit result are supplied by runtime services.

The [C binding](compiled-callbacks.md#rebinding-inside-a-manager)
replaces Echo throughout this example and proves agreement on every
completed result and final public state given space for one native call.

#### Using one proof across bindings

[StatementProjection.v](../theories/Palladium/StatementProjection.v)
takes a projection of runtime worlds, a private invariant, and proofs
for expressions, entry and exit at every handled stack. It transfers
each completed execution to the public relation, including the local
vector left by an exceptional prefix. A concrete binding may admit
fewer results. Progress and terminating executions require their own
proofs.

[JobProjection.v](../theories/Palladium/JobProjection.v) lifts this
comparison to two operational jobs with exact completed effects.
For a deterministic public result and world, one concrete witness
also proves the converse. The theorem retains the pending indicator
and any extra facts proved about the private witness.

[StatementServices.v](../theories/Palladium/StatementServices.v)
lifts the needed expression services into the extended world and
hides private state in the resulting Iris contract. Calls may change
that state, including inside a handler. The
[generated Echo example](compiled-callbacks.md#rebinding-a-local-before-catching-an-error)
uses these rules with its private C memory, installation invariant and
history of increments. The original public postcondition still applies.

#### Running a statement as a callback

A caller can pass a zero-argument closure to Relay. For example,
`relay(lambda: rebound_local(fail, kind, manager, echo))` calls
the [handler above](#rebinding-a-caught-name) with the four captured
objects. This example starts with no active exception. The stack
holds Relay's return address while the handler runs its own methods
and calls Echo. The handler's result is either object 6 or exception
13. Its local slots stay private.

[JobFrame.v](../theories/Palladium/JobFrame.v) installs a sequential
job as a participant. Each body step advances its program counter
inside the caller's machine. A final step returns to the suspended
stack only if the pending indicator matches the returned object or
exception. [JobFrameRuns.v](../theories/Palladium/JobFrameRuns.v)
proves this operational correspondence with exact step counts, and
[JobFrameWP.v](../theories/Palladium/JobFrameWP.v) transfers an Iris
proof of the body to the shared calling convention.

[StatementFrame.v](../theories/Palladium/StatementFrame.v) acquires
fresh roots for each local, the code and tables, and the supplied
handler slots. It releases the final locals separately from the
caller's original argument loans. The entry rule requires the chosen
inputs and active scope to be live, and the body proof to use that
scope. This models a supplied environment. Inferring closure captures,
globals and exception state from source is outside this rule.
[JobFrameGraph.v](../theories/Palladium/JobFrameGraph.v) links
these jobs to the abstract native protocol.

[ReboundRelay.v](../theories/Palladium/ReboundRelay.v) derives the
four inputs and code liveness from the closure's strong edges.
[ReboundRelaySafety.v](../theories/Palladium/ReboundRelaySafety.v)
proves safety and a completed run from roots for just Relay and the
closure. The callee has an explicit inner registry for the Python
manager methods and Echo. It shares the enclosing runtime state
throughout. The [generated C run](compiled-callbacks.md#calling-a-handler-through-relay)
also tracks private temporary storage during reentry.

#### Reading a handler from a frame

```python
def inspect_current(reader):
    return reader()
```

[HandledProgram.v](../theories/Palladium/HandledProgram.v) checks a
single positional argument and evaluates this call. The receiver of
the call is whatever the caller passed. Choosing the known reader
models the behavior of `sys.exception` for these inputs. Two other
entries return a different object or raise. None of these rules
assumes a fixed global binding.

| Reader | Current slot | Outer slots, nearest first | Outcome |
| --- | --- | --- | --- |
| 52 | Empty | Empty, 13 | Return 13 |
| 52 | 17 | 13 | Return 17 |
| 52 | Empty | No outer handler | Return the Python `None` object 12 |
| 55 | 17 | 13 | Return 6 |
| 56 | 17 | 13 | Raise 13 |

[HandledRead.v](../theories/Palladium/HandledRead.v) proves that
the raw reader shares the [state getter](../theories/Iris/State.v)
contract when the state model exposes the same visible handler.
A new reference to the selected exception is independent of the
root for the handler and any pending exception. An empty result
requires no exception root. [HandledTask.v](../theories/Palladium/HandledTask.v)
takes a separate reference to `None` in this case. The raw read
preserves even an unrelated pending indicator. The Python frame
starts with a clear indicator.

[NativeFrame.v](../theories/Palladium/NativeFrame.v) uses the
same job rules on the native side of a call. [HandledSafety.v](../theories/Palladium/HandledSafety.v)
proves the result and safety from live input and handler roots,
given a reader with this contract and exact completing runs.
The proof applies to a single runtime operation and to
[a generated helper](compiled-callbacks.md#returning-an-optional-reference).

#### Reading the handler during cleanup

A handler can obtain the caught exception through a call even if it
has no local name for that exception. Here `inspect_current` is the
Python frame above.

```python
def observe_work(work, inspect_current, reader, cleanup):
    try:
        try:
            return work()
        except:
            return inspect_current(reader)
    finally:
        inspect_current(cleanup)
```

[ReadDuring.v](../theories/Palladium/ReadDuring.v) checks this program
and a version with `return inspect_current(cleanup)` in the last line.
Suppose the caller is handling exception 17, `work` raises 13 and
`cleanup` reads the current exception. The same exception can occur in
several slots. Each occupied slot owns its own reference.

| Handler action | Active during cleanup | Discard cleanup result | Return cleanup result |
| --- | --- | --- | --- |
| Read the current exception | 17 | Return 13 | Return 17 |
| Raise 13 again | 13 | Raise 13 | Return 13 |
| Return an unrelated object 6 | 17 | Return 6 | Return 17 |

[ReadDuringRuns.v](../theories/Palladium/ReadDuringRuns.v) derives
every completion from ordinary expression evaluation and the
handler and cleanup rules. [ScopeLoan.v](../theories/Palladium/ScopeLoan.v)
lets a runtime expose the current handler slots to a call or keep
them private. Both choices require the slots back at the new world.
The right to pop the saved frame stays with its caller.
[StatementLink.v](../theories/Palladium/StatementLink.v) uses this
split for calls in expressions and in manager entry and exit.
[CatchLink.v](../theories/Palladium/CatchLink.v) also supports it
while matching a typed handler.

[ReadDuringWP.v](../theories/Palladium/ReadDuringWP.v) loans the
current stack to the selected reader. Only that stack can justify
the dispatch label. The [class profile](../theories/Palladium/DirectManagers.v)
has no descriptors, and these two programs use no managers.
[ReadDuringSafety.v](../theories/Palladium/ReadDuringSafety.v)
combines safety with a completing run and liveness of the result,
locals, code and outer exceptions. The same proof covers the
[generated C reader](compiled-callbacks.md#reading-from-a-checked-handler).

#### Reading the handler in a context manager

```python
def probe_manager(manager, work, seen):
    with manager as seen:
        return work()
    return seen
```

[ReaderManager.v](../theories/Palladium/ReaderManager.v) stores two
callable objects on the manager's class. Both are Python frames
that call the same native reader. They have different code objects
and arities. The entry method reads the enclosing exception 17
and writes it into the old `seen` slot. If `work` raises 13,
[ReaderMethods.v](../theories/Palladium/ReaderMethods.v) proves
that the exit method sees 13. If the caller keeps a reference to
the original `seen`, that copy survives assignment even when the
body raises that same object.

[ReaderManagerRuns.v](../theories/Palladium/ReaderManagerRuns.v)
checks that a true verdict continues with `return seen`, a false
verdict propagates 13, and a failed test replaces 13 with 16.
Ordinary returns bypass the truth test. This version takes a
truth test as a runtime service. The next version discharges that
assumption for a checked Python method.

[ReaderRegistry.v](../theories/Palladium/ReaderRegistry.v) shares
the scope and frame proof with the cleanup example.
[ReaderManagerSafety.v](../theories/Palladium/ReaderManagerSafety.v)
checks the final local vector, result ownership and independent
caller roots. [ReadManagerClient.v](../examples/c_functions/ReadManagerClient.v)
uses the generated C getter in both methods and in the body. Its
`three_getters` case makes the body return the outer exception,
so three owned reads can refer to the same identity.

[ReaderRelay.v](../theories/Palladium/ReaderRelay.v) puts the
throwing case inside a zero-argument closure and passes it to a
native relay. The closure holds the code object and three inputs.
The active handler comes from the invocation. The same
[ownership proof](../theories/Palladium/ReaderRelaySafety.v)
works with an abstract reader or with a
[generated C reader inside the relay](compiled-callbacks.md#two-generated-helpers-in-one-call).
It accounts for the suspended relay argument independently of
the roots held inside the closure.

#### Running a Python truth test during exit

```python
def __bool__(self):
    return check(self, reader())
```

The exit method returns the exception that the body raised. The
manager must test the truth of that object while the handler is
still active. [CheckedVerdict.v](../theories/Palladium/CheckedVerdict.v)
finds `__bool__` on the class of object 13 and uses a function
descriptor to pass the receiver. Both this method and `check`
are checked Python frames. The reader selects the active object,
so the two arguments to `check` denote the same exception.

| What `check` does | Effect on the enclosing function |
| --- | --- |
| Returns the true singleton | Suppress the error and return the saved outer exception 17 |
| Returns the false singleton | Propagate 13 |
| Returns its second argument | Reject the non-Boolean result and raise the reserved type error 16 |
| Invokes another callback that raises 13 | Raise 13 from inside the method |

[VerdictResult.v](../theories/Palladium/VerdictResult.v) relates
the executable check to [Runtime.MethodTruth](../theories/Runtime/MethodTruth.v).
The slot evidence makes the length conversion irrelevant. This
specialization assumes stable singleton identities, a reserved type
error and effect-free releases of the result and target. It leaves
the callback's own effects unrestricted. [VerdictJob.v](../theories/Palladium/VerdictJob.v)
and [VerdictWP.v](../theories/Palladium/VerdictWP.v) sequence the
call and conversion. The handler root survives even if the unused
return value aliases it. On success the verdict itself is a scalar.

[ManagerTest.v](../theories/Palladium/ManagerTest.v) installs the
test in the existing statement machine. [CheckedManager.v](../theories/Palladium/CheckedManager.v)
proves that every completed run gives exactly the earlier service
outcome, including the resulting locals. The comparison is at
the manager boundary. A false result and a new raise of the same
object have different executions. [CheckedManagerWP.v](../theories/Palladium/CheckedManagerWP.v)
uses the ordinary call and scope rules. [CheckedManagerSafety.v](../theories/Palladium/CheckedManagerSafety.v)
also covers a normal return, which bypasses the entire truth test.
The [mixed example](compiled-callbacks.md#two-generated-helpers-in-one-call)
runs the generated handler getter during truth conversion.

### Reusing a proof with a partial runtime

A client that only reaches the integer constructor at 7 can use a
binding that only boxes 7. This is a narrower claim than providing a
general integer constructor. [SortProjection.v](../theories/Palladium/SortProjection.v)
checks the relevant sites of the [operand proof](#checking-scalar-and-object-operands).
One can cover the entire service list or follow each successful
continuation with its actual operands. A failed operation stops that
path. [SortMatch.v](../theories/Palladium/SortMatch.v) specializes
this rule to local loads, exact outcomes and individual call targets.
[SortLift.v](../theories/Palladium/SortLift.v) transfers the service
proof and root ledger to a binding with private state.

[CacheMachine.v](../theories/Palladium/CacheMachine.v) gives two
bindings for the earlier boxed call. Both count cache hits privately.
`RequireHit` can only box 7. `DelegateMiss` tests the scalar at
runtime and calls the public integer constructor on a miss. The
public graph is fixed at `EchoInstalled` for this example. Neither
binding needs global or attribute lookup.

| What happens on the call | `RequireHit` | `DelegateMiss` | New hits |
| --- | --- | --- | --- |
| Measurement raises | Raise 18 | Raise 18 | 0 |
| Measurement returns 7 and Echo succeeds | Return 17 | Return 17 | 1 |
| Measurement returns 7 and the callee fails | Raise 7 | Raise 7 | 1 |
| Measurement returns 300 | Stuck | Raise 19 | 0 |

[CacheSites.v](../theories/Palladium/CacheSites.v) proves the
conditions at the reached operands and shows why a projection for
every pair of instruction and stack would fail. [CacheRuns.v](../theories/Palladium/CacheRuns.v)
supplies exact results and executions for the supported cases.
[CacheSafety.v](../theories/Palladium/CacheSafety.v) reuses
`use_services` from the public proof, updating the private counter
and preserving every root, including aliases.
[`cache_all_inputs`](../theories/Palladium/CacheMiss.v) proves an
equivalence for these bindings and this frame. Safety for every pair
of live inputs holds precisely when the measurement mode excludes
300 or the binding delegates misses. For the converse, four steps
reach a frame with scalar 300 and the saved Echo callable. Without
the fallback, the next instruction has no successor.

### Choosing which lookups to implement

The [service plan](../theories/Palladium/ServiceUse.v) identifies
requests from the formal parameters, the code pools and the actual
positional arguments. The pair below is the receiver identity and
the dynamic name identity.

```coq
From Stdlib Require Import String List.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ServiceUse.
Local Open Scope string_scope.

Definition get_by_name :=
  Body 9 ["obj";"name"] (Pools [] [])
    (Expr.Return (Expr.GetAttr (Expr.Local "obj") (Expr.Local "name"))).

Example needed_lookup :
  snd <$> service_plan get_by_name [2;12] = Some [AttributeRead 2 12].
Proof. reflexivity. Qed.
```

An expression that loads the same name from a code literal produces
the same request. [ServiceTests.v](../theories/Palladium/ServiceTests.v)
also checks repeated aliases and a name returned by a callback.
A callback result has no predictable identity at this level, so the
latter example passes the operand check but gets no finite plan.
The [next example](#resolving-a-field-name-returned-by-a-callback)
shows how to restart the planner with the missing evidence.

A successful plan describes the direct frame operations on object or
integer inputs. The dispatcher handles nested calls. An implementation
of a requested operation still needs to account for all its effects,
including descriptor calls and exception handling. The plan neither
certifies a Unicode payload nor chooses the result of a lookup.

[ServicePass.v](../theories/Palladium/ServicePass.v) tracks known
operands through loads, writes to the temporary stack and calls.
[ServiceFrame.v](../theories/Palladium/ServiceFrame.v) checks each
selected frame. [ServiceStack.v](../theories/Palladium/ServiceStack.v)
turns those checks into obligations about actual call results.
[ServiceRuns.v](../theories/Palladium/ServiceRuns.v) proves that
restricting the Python participant to the checked services preserves
every finite prefix, including its exact stack, pending exception,
world and step count. This holds with an arbitrary unchanged native
participant. The [existing semantic proofs](../theories/Palladium/SortReuse.v)
supply the [same ownership obligations](../theories/Palladium/ServiceProof.v),
so the [linker](../theories/Palladium/ServiceLink.v) can expose the
restricted stack's Iris call contract.

The [global-rebinding example](../theories/Palladium/ServiceGlobal.v)
needs `GlobalRead 12` and `AttributeRead 2 13`. It reads global name
12 twice, with an intervening class descriptor that can change the
binding. Both services are necessary on this program.
[ServiceRequired.v](../theories/Palladium/ServiceRequired.v) shows
that omitting the first blocks after two steps. Supplying only the
first blocks after ten, inside the nested frame with the original
callable saved. The [stuck-state proof](../theories/Palladium/ForcedSafety.v)
distinguishes a missing service from a service that raises.

In the [bound-method example](../theories/Palladium/ServiceBound.v),
the requests are `AttributeRead 2 12` and `AttributeRead 2 13`.
The first lookup still allocates a wrapper, and its code can use
the original function after a class edit. A later lookup of the
same pair selects the replacement.

### Resolving a field name returned by a callback

```coq
Expr.Return
  (Expr.GetAttr (Expr.Local "obj")
    (Expr.Call (Expr.Local "relay") [Expr.Local "fetch"]))
```

The [caller](../theories/Palladium/DynamicName.v) saves `obj` before
computing the name. This uses the runtime's dynamic attribute operation.
The [positional call proof](#calling-getattr-through-an-alias) shows
which evidence lets an ordinary call use the same operation.

The native relay calls a Python frame that reads `obj.field`. That
first lookup changes the class's fallback method. The caller keeps the
original receiver alive while the relay runs. The table shows the two
[proved cases](../theories/Palladium/DynamicCalls.v).

| Result from the relay | What happens in the caller |
| --- | --- |
| String 6, with [payload `"field"`](../theories/Palladium/DynamicLookup.v) | The second lookup uses the replacement method and returns receiver 2 with an independent root. |
| Exception 7 | The frame propagates 7 and skips the second lookup. The class change persists. |

The [stack invariant](../theories/Palladium/FutureStack.v) checks a
saved caller against every result and world its callee can produce.
A call that runs forever never resumes its caller. The
[frame rule](../theories/Palladium/FutureFrame.v) takes the same
approach to the remaining instructions. On success,
[`path_scan`](../theories/Palladium/FutureOperands.v) restarts the
planner with the actual operands. In this example, the caller and
the nested frame together need just
[`AttributeRead 2 6`](../theories/Palladium/DynamicPaths.v).

The [step proof](../theories/Palladium/FutureLockstep.v) and
[execution proof](../theories/Palladium/FutureRuns.v) use facts from
the original stack to show that the restricted stack has exactly
the [same finite traces](../theories/Palladium/FutureProgram.v).
[FutureProof.v](../theories/Palladium/FutureProof.v) transfers the
ownership requirements. The [Iris linker](../theories/Palladium/FutureLink.v)
uses the [original frame proofs](../theories/Palladium/DynamicOwnership.v)
to establish [safety from an initialized graph](../theories/Palladium/DynamicSafety.v),
including the returned or pending root and the exact event history.
The relay here is the [abstract native participant](interop.md#the-shared-stack).

## Guarded callbacks

```python
def forward(g):
    return g()
```

The proof of `forward` may use the runtime's call contract inside
its body. To avoid circular reasoning, the linker gives it a
**guarded** hypothesis, written `▷ call_spec` in Iris.
[ExpressionForward.v](../theories/Palladium/ExpressionForward.v)
makes that hypothesis available after the machine actually reads
`g`. [ExpressionCallWP.v](../theories/Palladium/ExpressionCallWP.v)
then passes the evaluated callable and argument loans to the
nested call. The proof must justify the transition binding for
that particular invocation.

[ExpressionLink.v](../theories/Palladium/ExpressionLink.v) uses
`link_recursive` for a table whose selection depends on callable
identity and arguments. This forwarding frame accepts one argument.
Its nested call takes zero arguments, so a different entry must
handle it. The other entries in this example implement abstract
runtime transitions. [ExpressionTransition.v](../theories/Palladium/ExpressionTransition.v)
covers an entry that changes state outside the object graph.
[ExpressionLinkSafety.v](../theories/Palladium/ExpressionLinkSafety.v)
initializes the graph and derives operational safety for the compiled
frame from the linked contract.

[ExpressionLinkCases.v](../theories/Palladium/ExpressionLinkCases.v)
allows a native callback to choose either exit. The proof covers
both and supplies both traces, starting with a counter of `w`.

| Callback exit | Counter | Pending | Abstract steps |
| --- | --- | --- | --- |
| Returns itself, object 3 | `w + 1` | Clear | 3 |
| Raises object 7 | `w + 2` | Object 7 | 2 |

The exception skips the final return instruction. The proof runs
the Palladium frame with the abstract callback relation. Connecting
a particular C or Rust implementation requires a separate argument
that its execution realizes the selected transition.

## Recursive calls on the shared stack

```python
def forward(x):
    return x.next(x)
```

Here the same function can call itself. The data descriptor
`next` chooses a callable and updates a counter before evaluation of
the argument. Its getter takes priority over an instance attribute
that would always return Echo.
[RecursiveModel.v](../theories/Palladium/RecursiveModel.v) gives
the object graph, including the code object's names tuple and the
`str` identity for `"next"`. The counter belongs to the runtime
model. The evaluator has no recursion bound.

[RecursiveBody.v](../theories/Palladium/RecursiveBody.v) lowers the
body to five instructions. The
[frame participant](../theories/Palladium/FrameControl.v) executes
the first four, then suspends at `InvokeObject` and asks the
[shared stack](interop.md#the-shared-stack) to run the callee.
The stack executes an abstract native participant for Echo.
[FrameStackRuns.v](../theories/Palladium/FrameStackRuns.v) connects
completed calls to expression execution.

| Initial descriptor state | Outcome | Shared stack steps |
| --- | --- | --- |
| `Countdown n CallEcho` | Echo returns the original receiver with an independent root | `9 * (n + 1) + 3` |
| `Countdown n BadCall` | Calling the literal string raises object 7, which stays pending | `8 * (n + 1) + 3` |
| `Endless` | No return or exception | Every six steps add one suspended caller |

[RecursiveTyping.v](../theories/Palladium/RecursiveTyping.v)
uses [frame_chain](../theories/Palladium/FrameChain.v) to verify
`x.next` separately. The suffix gets the selected identity and
the updated world. The [open typing rule](../theories/Palladium/FrameOpenTyping.v)
lets it invoke the linked callee. This preserves each frame's roots
even when the callee aliases a caller or a name literal.
[RecursiveSafety.v](../theories/Palladium/RecursiveSafety.v)
proves `NotStuck` from an initialized heap for all three cases.

[RecursiveSteps.v](../theories/Palladium/RecursiveSteps.v) counts
six steps down and three steps back per Python frame. Exceptional
unwinding skips the return instruction. The final dispatch, native
response and transfer out of the empty stack add three steps.
[RecursiveRuns.v](../theories/Palladium/RecursiveRuns.v) proves
the exact counts and excludes any finite exit for `Endless`.
[RecursiveCases.v](../theories/Palladium/RecursiveCases.v) shows
why the distinction matters. An atomic call needs a completed result
to make progress. The shared stack can keep taking safe steps forever.
This example abstracts away physical stack limits and Python recursion
checks.

## A first proof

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

Start with a two-item list whose class uses the stored length. Let
`f` append its receiver to itself. The program below checks a stale
claim and proves the new result. After the
[local build](../README.md#check-the-proofs), save this block as
`/tmp/Probe.v` and run
`rocq compile -Q theories SnakeEyes /tmp/Probe.v` from the repository
root inside `nix develop`.

```coq
From Stdlib Require Import String ZArith.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.Palladium Require Import Language Sequences Safety Examples
  Named NamedExamples Analysis Infer InferAdequacy InferExamples.
Local Open Scope string_scope.

Definition probe : named string hook :=
  NCopy "y" "x" (NCall AppendSelf "y" (NReturnLength "x")).

Example stale_count :
  check_value TrackUpdates 100%Z ListPayload "x"
    (starting_facts receiver_items) probe 2%Z = false.
Proof. reflexivity. Qed.

Example current_count :
  named_safe ListPayload probe
    (fun out state => out = Returned 3%Z /\ exit_valid objects out state).
Proof. apply (checked_value TrackUpdates). reflexivity. Qed.
```

`TrackUpdates` follows the write through `y`. The checker calculates
a stored count of 3 and preserves the class's length slot.
`reflexivity` verifies that calculation. The second proof uses
[`checked_value`](../theories/Palladium/InferExamples.v) to turn
it into a statement about all executions from the example heap.
No reachable frame gets stuck. Every exit returns 3 with a clear
exception indicator and a closed heap. This example assumes a
successful append. [A fallible append](#computing-a-refinement)
also admits an exceptional exit.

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

`ReturnLength i` is a verified shortcut for
`BindLength i (ReturnScalar 0)`. Both invoke the length operation
exactly once. On success the expanded form takes two steps, since it
also reads the fresh register. On failure both forms take one step
and leave the same exception pending. Neither operation allocates a
Python integer. The bounded length is returned as a scalar.

[LengthFusion.v](../theories/Palladium/LengthFusion.v) proves the
step counts and equality of the possible outcomes and final states.
`return_length_safe` also proves equivalent safety for every
postcondition, including when a method has no successor or the receiver
index is invalid. It uses the
[sequential safety rules](../theories/Palladium/SequentialSafety.v)
to check progress and every possible successor.
[LengthFusionTyping.v](../theories/Palladium/LengthFusionTyping.v)
proves that the same Iris typing judgment holds for either form. On a
successful read, the expanded form carries any linear postcondition
through the register instruction without copying it.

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
by promoting a structural borrow. The caller gets its original share
of the sequence back before `next` starts.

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

### Two readers of one tuple

[TupleReaders.v](../theories/Palladium/TupleReaders.v) links two
clients. The first reads tuple position `i` and invokes a guard that
checks object identity against a captured identity. A match returns
the tuple to the second client. On a mismatch the first client catches
the exception, moves it into a local and re-raises it. The second
client reads position `j` and turns a guard failure into zero. Both
propagate an index error. The guard compares identities directly and
never invokes an equality method.

[TupleExamples.v](../theories/Palladium/TupleExamples.v) initializes a
tuple subclass with payload `[4, 4, 6, 5]` and a raising length slot.
Here the guard expects identity 4 and the reserved exception is 5.

| First index | Second index | Exit | Machine steps |
| --- | --- | --- | --- |
| 0 | 1 | Returns 1 after reading the same object twice | 8 |
| 1 | 2 | Returns 0 with a clear indicator | 9 |
| 2 | 1 | Re-raises 5 before the second client starts | 5 |
| −1 | 0 | Raises 5 on the first read | 2 |
| 0 | 4 | Raises 5 on the second read | 6 |

The examples also put the exception itself in the projected local.
No distinctness assumptions separate the selected object, tuple,
guard target and exception. The first client hands off one root of the
tuple. Each client retains its own fraction of the structural permission.
[Projection.v](../theories/Palladium/Projection.v) takes a temporary
loan from a local. A successful projection acquires a separate root
for the item and restores the original fraction. A miss restores the
same fraction with an exception pending.
[SharedReaders.v](../theories/Palladium/SharedReaders.v) recombines
the two fractions on either exit.

[SequenceImport.v](../theories/Palladium/SequenceImport.v) initializes
an arbitrary closed graph with a consistent sequence table.
[TupleSafety.v](../theories/Palladium/TupleSafety.v) derives safety,
the result and the final live tuple from Iris typing. Independently,
[TupleTrace.v](../theories/Palladium/TupleTrace.v) uses
[FixedFrame.v](../theories/Palladium/FixedFrame.v) to characterize
every completed execution in both directions, including its cost,
the exact pending exception and preservation of the entire world.
These counts include frame handoff and exception capture.

### Letting an item outlive its tuple

A projected item can escape by itself. The code is
`BindItem 0 i (ReturnObject 0)`. Given a published tuple, this
returns the item after three steps or raises on the first step.
[ProjectionRuns.v](../theories/Palladium/ProjectionRuns.v) proves
the ordinary fractional typing rule and the exact executions.
[TupleRelation.v](../theories/Palladium/TupleRelation.v) proves
equivalence to the shared graph relation
`array_read (tuple_arrays fault)` for this profile.

To reason about reclaiming the tuple, we also need to account for
**all** remaining roots. [ProjectionRoots.v](../theories/Palladium/ProjectionRoots.v)
proves a stronger WP that tracks an arbitrary multiset of outside
roots. Initially the frame contributes a receiver root and the runtime
reserves a root for the exception. On success the receiver root is
replaced by the result root. On a miss the pending exception gets
another root, even when it has the same identity as the reserved one.
`projection_handoff` recovers the usual return convention from this
precise result.

[SequenceSweep.v](../theories/Palladium/SequenceSweep.v) collects
unreachable storage owners, removing their rows and retaining
tombstones for the object identities. The collector needs exclusive
permissions for the candidate rows and records only.
[BorrowSweep.v](../theories/Palladium/BorrowSweep.v) shows that those
permissions exclude any outstanding structural borrow of a candidate.
A borrow of a survivor can stay live across the sweep.

[ProjectionSweep.v](../theories/Palladium/ProjectionSweep.v) and
[ProjectionCaller.v](../theories/Palladium/ProjectionCaller.v) compose
the callee, an explicit collector boundary and a second frame that
can inspect a returned object's record. The second WP takes a fresh
machine token for the swept world and uses the graph resources from
the first WP. The first machine's terminal token still describes the
original world. The step counts omit the optional collection step.

[TupleEscape.v](../theories/Palladium/TupleEscape.v) projects identity
4 from tuple 3. With no outside roots the sweep retires 3, removes
its row and keeps 4. The resumed caller inspects 4 in two steps.
With an outside root for 3, the row and all its items survive. A
failed read skips the caller. Returning 5 normally and raising 5
produce the same swept graph but different return channels, pending
exceptions and root counts after the caller exits.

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
[ReturnScalarCall.v](../theories/Palladium/ReturnScalarCall.v) does the
same for `BindLength`. A method can change the receiver or raise while
leaving this frame's result channel empty.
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
The proof uses semantic typing directly. The linked checker below can
also derive the object and caller judgments automatically.

### Removing and returning one item

[ReturnUpdate.v](../theories/Palladium/ReturnUpdate.v) factors the
clear example into a reusable pattern. Read an item into a new local,
invoke an update on the original list, then return the local. The read
promotes the item to an independent root. The update can remove all
edges to the item, even if it is the receiver itself.
`read_update_typed` asks the update proof to supply the new payload
on success and restore the original one on error.
[NamedUpdate.v](../theories/Palladium/NamedUpdate.v) lowers this
pattern with distinct local names and transports terminating traces
back to named code.

For a list with a known initial count, [ListPop.v](../theories/Palladium/ListPop.v)
adjusts a negative index once by that count. A valid index selects one
occurrence. The callback deletes its one-element slice by replacing it
with the empty sequence. [PopRules.v](../theories/Palladium/PopRules.v)
proves that the prefix and suffix retain their order. The proof uses
the existing slice and root-transfer rules. This profile allows a
failure before the write and defers collection during the update.
It models a payload operation. Python method lookup and user-defined
index conversions are outside this example.

[PopExamples.v](../theories/Palladium/PopExamples.v) proves
`named_pop_exact`. Its result relation includes every terminating
result from the example heap, and every allowed result has a
terminating trace. For the same starting list `[4, 6, 3]` the
fallible profile admits both outcomes at index `-2`.

| Index | Outcome | Final list | Machine steps |
| --- | --- | --- | --- |
| `-2` | Returns object 6 | `[4, 3]` | 4 |
| `-2` | Update fails with pending exception 5 | `[4, 6, 3]` | 2 |
| `-4` | Read fails with pending exception 5 | `[4, 6, 3]` | 1 |

### Resolving a negative index at runtime

The program `pop_program (-1)` in
[RelativeExamples.v](../theories/Palladium/RelativeExamples.v)
uses the same instructions for any input size. The
[relative indexing model](../theories/Palladium/RelativeIndex.v)
reads the published count each time it resolves an index. The
ordinary raw model continues to reject negative indices.

Suppose the payload is `[4, 6]` and the effective length method
reports 7. Using `len(xs) - 1` as an index requests item 6 and
raises. Index `-1` selects position 1, returns object
6 and leaves `[4]`. The same program on `[4, 6, 3]` returns object
3, the receiver itself.

[GuardedAction.v](../theories/Palladium/GuardedAction.v) restricts an
operation specification to states that follow from the caller’s
resources. On those states the implementation must still be enabled
and every one of its results must meet the specification.
[RelativePop.v](../theories/Palladium/RelativePop.v) uses the
receiver’s published payload as this evidence before both the read and
the deletion. The read preserves the payload. The proof would need
fresh evidence if user code could run between the two operations.

### Specializing a relative position

[UpdateTrace.v](../theories/Palladium/UpdateTrace.v) describes a
read followed by an update using the selected object. Erasing the
step count gives the same relation as sequencing the two runtime
effects and returning the object. [NamedTrace.v](../theories/Palladium/NamedTrace.v)
proves both directions between this relation and named execution,
including the world, object channel and pending exception.

[PopLowering.v](../theories/Palladium/PopLowering.v) proves that the
runtime-index program and its known-count specialization have the same
terminating executions, step counts and final states. For a negative
index the specialization needs evidence of the actual payload count.
For a nonnegative index it needs no count evidence. The proof compares
the two updates only in states reached by a successful read.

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

[NamedFrames.v](../theories/Palladium/NamedFrames.v) lowers the two
named bodies independently. The caller can name its argument `x`
even if the callee used `list` and `item`. Either callee name is
unbound in the caller. [Lockstep.v](../theories/Palladium/Lockstep.v)
provides the shared proof that lowering preserves results, step counts
and states in both directions.
[FrameNameExamples.v](../theories/Palladium/FrameNameExamples.v)
lifts the self-edge round trip, including its ten-step bound, to
named code.

### Measuring a popped object

The [named examples](../theories/Palladium/PopCallerExamples.v) run a
callee that pops the last item from list 3, then a caller that returns
the length of that item. Object 7 is a second list containing `[4]`.
The numbers in the payload column are object identities.

| List 3 before the call | Length method on the returned object | Result | List 3 on exit |
| --- | --- | --- | --- |
| `[4, 6, 3]` | Stored length | 2 | `[4, 6]` |
| `[4, 6, 7]` | Stored length | 1 | `[4, 6]` |
| `[4, 6, 7]` | Override returning 9 | 9 | `[4, 6]` |
| `[4, 6, 7]` | Missing | Exception | `[4, 6]` |
| `[4, 6, 7]` | Skipped after resize failure | Exception | `[4, 6, 7]` |

The [frame rule](../theories/Palladium/Framing.v) carries an arbitrary
fixed Iris assertion across all instructions and both kinds of exit.
It can hold a separate list’s linear storage permission. A fact about
the current slot table needs its own preservation proof.
[FramedReturn.v](../theories/Palladium/FramedReturn.v) passes this
assertion to the continuation. [`pop_then`](../theories/Palladium/PopThen.v)
also provides the shortened list and the identity that was selected.

[PopMeasurement.v](../theories/Palladium/PopMeasurement.v) chooses which
permission justifies the length read. An alias uses the updated source
permission. A different list uses the framed permission. The
[initialization proof](../theories/Palladium/PopBootstrap.v) starts with
a single local root. [PopWorld.v](../theories/Palladium/PopWorld.v)
extracts the required permissions from an arbitrary consistent sequence
world, including worlds with unrelated rows. [PopObserved.v](../theories/Palladium/PopObserved.v)
recovers the two rows when distinct. [PopSafety.v](../theories/Palladium/PopSafety.v)
proves safety with the final heap, pending indicator, slot table and
payload facts.

[FrameExecution.v](../theories/Palladium/FrameExecution.v) splits a
terminating run into a callee, one delivery step and a caller.
[`measurement_exact`](../theories/Palladium/MeasuredUpdate.v) proves
that reading, updating and then measuring the returned object has
the same results and final worlds as sequencing the runtime effects
with [`chain`](../theories/Runtime/Effects.v).
[PopTrace.v](../theories/Palladium/PopTrace.v) derives two Palladium
steps for an index miss, three for rollback, and six for successful
deletion followed by a measurement, including a measurement that raises.

### Checking results together with post-states

Suppose the last cell of `xs` points to `xs` itself. A caller pops
that cell and measures the returned object. Can it conclude that
an exception leaves `xs` unchanged? With a fallible deletion and a
missing length method, the [computed report](../theories/Palladium/PopCaseExamples.v)
contains both possibilities.

| Outcome | Final contents of object 3 | Cause |
| --- | --- | --- |
| `Raised 5` | `[4, 6]` | Deletion committed, then the length call failed |
| `Raised 5` | `[4, 6, 3]` | Deletion rolled back |

[CaseAnalysis.v](../theories/Palladium/CaseAnalysis.v) pairs every
outcome with its own abstract state. `chain_cases` runs the caller's
analysis on each successful return and forwards each exception without
entering the caller. A missing report (`None`) means the analysis
cannot justify a reachable continuation. For example,
[`pop_report`](../theories/Palladium/PopCases.v) declines a list outside
the two tracked identities. A missed index still yields a report because
no object reaches the caller.

[`chain_typed`](../theories/Palladium/CaseTyping.v) turns successful
composition into a two-frame Iris typing derivation. The user of this
rule supplies the callee's typing proof, ownership for each result
case and a caller proof for each reachable success.
[PopCaseTyping.v](../theories/Palladium/PopCaseTyping.v) instantiates
the rule with the source list and an optional distinct list. If both
names denote the source, the caller uses its shortened payload exactly
once. The effective class slot determines how that payload is measured.

[`check_pop_sound`](../theories/Palladium/PopCaseSafety.v) proves
safety from an initialized heap and validates a Boolean predicate on
every exit. For a computed report, [`check_pop_counterexample`](../theories/Palladium/PopCaseExecution.v)
gives a terminating run violating any rejected predicate. This converse
uses the abstract model where an enabled rollback is genuinely possible.
The concrete CPython capacity assumptions can rule that branch out.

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

### Retrying an append

[ObjectCatchChecks.v](../theories/Palladium/ObjectCatchChecks.v)
uses a two-item list. A callback through an alias tries to append
the list to itself. If the call fails before the write, the handler
inspects the captured error and retries with a guaranteed append.
Both branches read item 2 and return it to a caller that takes its
length. `checked_retry_caller` proves that every exit returns 3.
Without the retry, the handler still sees two items and the read can
raise. [ObjectCatchTrace.v](../theories/Palladium/ObjectCatchTrace.v)
exhibits runs from the same heap taking five steps on immediate
success and eight after a retry.

The checker tracks which locals hold captured exceptions, independently
of the facts about receiver identity. Copies preserve both facts. A raw
item read gives no evidence that the item is an exception.
[ObjectHandlers.v](../theories/Palladium/ObjectHandlers.v)
uses this distinction to justify re-raising a copied error or an
earlier capture after a second failure. This profile has one reserved
exception object. [HookOperation.v](../theories/Palladium/HookOperation.v)
and [DispatchJoin.v](../theories/Palladium/DispatchJoin.v) share
the callback proof for arbitrary live objects and the rule for covering
reachable branches with the scalar checker.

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

## Testing an object

Suppose `x` and `y` denote the same list, initially `[4, 4]`. The class
implements `__bool__` by appending the receiver to itself and returning
`False`. Then this program returns **3**.

```python
if x:
    return 0
return len(y)
```

[TruthExamples.v](../theories/Palladium/TruthExamples.v) writes the
test as `if_truth 0 (ThenRun (ReturnConstant 0)) (ThenRun (ReturnLength 1))`.
The first local supplies the receiver for the method and the second
one observes the updated list. Each alias has a root. Both use the
same payload permission. In
[TruthMutation.v](../theories/Palladium/TruthMutation.v) the method
appends and then raises. The proof recovers the updated payload
`[4, 4, 3]` and the pending exception. Neither continuation runs.

[Decision.v](../theories/Palladium/Decision.v) adds a finite prefix
of tests to ordinary programs. A test names a runtime query and a local
index. It can change the heap or raise. A leaf runs a regular frame
with the existing locals and saved scalars. This interface allows
nested tests before a leaf, with a single selected branch per query.
[DecisionWP.v](../theories/Palladium/DecisionWP.v) embeds an existing
leaf WP. [DecisionTyping.v](../theories/Palladium/DecisionTyping.v)
uses a separate environment for each reachable outcome. Both keep
the same local identities. [DecisionSafety.v](../theories/Palladium/DecisionSafety.v)
and the base machine share [the state agreement proof](../theories/Palladium/TokenAdequacy.v).

[TruthTest.v](../theories/Palladium/TruthTest.v) implements the
[generic truth contract](../theories/Iris/Truth.v) for a query using
[Runtime.Truth](../theories/Runtime/Truth.v). An effective boolean
method takes precedence over the effective truth-length method. With
neither method, the answer is true. [TruthSequence.v](../theories/Palladium/TruthSequence.v)
uses a fixed class table of effective boolean methods. Each method
calls a hook, then returns a boolean or raises the reserved exception.
The hook can update the payload and replace the length method. This
profile uses the ordinary length slot for truth as well. The shared
contract permits different effective slots for the two operations.

### What the checker learns

[DecisionAnalysis.v](../theories/Palladium/DecisionAnalysis.v) and
[DecisionProof.v](../theories/Palladium/DecisionProof.v) accept a
query analyzer and a separate analyzer for the leaves. The query
predicts new facts for each possible branch and records whether an
error can escape. [DecisionScope.v](../theories/Palladium/DecisionScope.v)
checks indices even in branches that cannot execute. A missing receiver
or a query with no legal successor would still prevent a machine step.

[TruthPredict.v](../theories/Palladium/TruthPredict.v) uses that interface
with the existing alias and length analysis. A false result from the
stored-length route establishes that the payload is empty. Neither
an override returning zero nor a boolean method returning false
justifies that inference. Unknown length dispatch keeps both answers
and the possibility of error. [TruthFallback.v](../theories/Palladium/TruthFallback.v)
proves the fallback through the Iris contract.
[QueryTransfer.v](../theories/Palladium/QueryTransfer.v) accounts for
the callback's effects and any changes to the pending exception during
result conversion. [TruthType.v](../theories/Palladium/TruthType.v)
uses both proofs to type checked programs, and
[TruthSafety.v](../theories/Palladium/TruthSafety.v) starts from a closed
heap with an arbitrary number of aliases and an explicit method table.

[DecisionTrace.v](../theories/Palladium/DecisionTrace.v) preserves the
step count of the selected leaf. [TruthRun.v](../theories/Palladium/TruthRun.v)
proves a two-way correspondence to the runtime relation for a test
returning 0 or 1. One instruction performs the query and a second
returns the scalar. An exceptional test takes only the first step.
[DecisionObserve.v](../theories/Palladium/DecisionObserve.v) combines
these execution facts with a typing proof and bounds the instructions
needed to finish.

### Returning an operand

For two already evaluated locals, `return x or y` tests only `x` and
returns an **object**. It returns `x` if the test succeeds with true
and `y` on false. For `return x and y`, swap the two branches. A
failed test propagates its exception.

[DecisionObject.v](../theories/Palladium/DecisionObject.v) combines
the decision and object-return rules. [Select.v](../theories/Palladium/Select.v)
proves the operational correspondence for selecting any two locals.
[SelectType.v](../theories/Palladium/SelectType.v) transfers one root
to the caller after a successful test. The input roots can alias.

Consider a list `x` whose truth method reads its stored count.
If `x or y` returns a distinct `y`, we learn that `x` was empty.
When both names denote the same list, returning that identity tells
us nothing about its size. [SelectReport.v](../theories/Palladium/SelectReport.v)
retains one candidate per possible path, including repeated identities.
Each candidate carries facts about the **tested receiver**.
[SelectChecks.v](../theories/Palladium/SelectChecks.v) proves these
reports sound. [SelectSafety.v](../theories/Palladium/SelectSafety.v)
and [SelectExamples.v](../theories/Palladium/SelectExamples.v) take
the checker through to the machine and give the nonempty counterexample.

The test itself can remove the last edges to the eventual result.
Start with `x = [y, y]` and let `x.__bool__` clear the list and return
false. With no outside roots, the caller observes the following after
a sweep.

| Expression | Returned object | Object eligible for collection |
| --- | --- | --- |
| `x or y` | The detached item `y` | The list `x` |
| `x and y` | The empty list `x` | The old item `y` |

[SelectUpdate.v](../theories/Palladium/SelectUpdate.v) updates the
object graph and storage snapshot together. [SelectRoots.v](../theories/Palladium/SelectRoots.v)
counts both local roots separately and replaces them with a single
output or pending root. [SelectCollect.v](../theories/Palladium/SelectCollect.v)
hands that same graph through a collector boundary to a second frame.
[SelectCollectCases.v](../theories/Palladium/SelectCollectCases.v)
also checks an error after creating a self-edge. The unreachable
cycle is reclaimed. An external alias keeps it alive.

### Measuring a selected operand

Consider a second frame that receives `x or y` and returns the length
of that object. The truth test of `x` can replace a length method
before it returns false. Let `x` have two stored items and `y` have
one. Assume both initially use the stored length.

| Effect of the test | Relationship | Length seen by the caller |
| --- | --- | --- |
| Install a length method returning 7 | Distinct objects of the same class | 7 |
| Install that method | Objects of different classes | 1 |
| Install a length method that raises | Distinct objects of the same class | Pending exception |
| Clear the list | Distinct objects of the same class | 1 |
| Clear the list | Both names denote `x` | 0 |

In this model a slot installation updates precisely one effective
class entry. The effect on an unrelated class depends on that
assumption. The more permissive `Reconfigure` action discards both
slot predictions. The payload count of a distinct list survives
either action.

[MeasureReport.v](../theories/Palladium/MeasureReport.v) analyzes
each candidate before joining its possible results. When an operand
aliases `x`, it uses the facts about `x` **after** the test. For a
distinct object it uses optional facts about the other row and
whether the two classes agree. [MeasureTransfer.v](../theories/Palladium/MeasureTransfer.v)
justifies the update. An unknown right operand can still be selected
and measured. Its summary allows a bounded length or an exception.

[MeasureCaller.v](../theories/Palladium/MeasureCaller.v) releases the
caller’s one local root on either outcome of the length operation.
An exception from the test skips the entire caller. An exception
from length instead requires a new pending root before releasing
the local. [MeasureSweep.v](../theories/Palladium/MeasureSweep.v)
passes the same root ledger through collection. The tested object
can retire while its change to the selected object's class remains
visible.

[MeasureSafety.v](../theories/Palladium/MeasureSafety.v) applies the
typing and collection theorems to the same execution, so they see
the same callback outcome even on nondeterministic paths. Its
conclusion gives safety for the selection and the exact step count,
result and final pending state for the measurement after the sweep.
[MeasureExamples.v](../theories/Palladium/MeasureExamples.v) checks
the cases in the table.

[MeasureStages.v](../theories/Palladium/MeasureStages.v) exhibits
both exceptional executions. The same pending exception can arise
while selecting an operand or when measuring the selected object.

The checker can also prove a useful lower bound. It needs distinct
operands, no boolean override on `x` and evidence that both calls
read its unchanged stored length. Then `x or y` selecting `x` implies
a positive length for `x`. Likewise `x and y` selecting `x` proves a
zero length. If `y` has length one and the count of `x` is unknown,
[StableMeasure.v](../theories/Palladium/StableMeasure.v) proves that
a successful measurement of `x or y` is at least one. It also gives
zero-result counterexamples for aliases and boolean overrides.

## A length method that clears its receiver

[DrainingLength.v](../theories/Palladium/DrainingLength.v) shows why
the length implementation matters. A named length body reads the
stored count, clears the list and returns its saved value. On a list
containing only itself the truth query gets one and selects the
list. The same body on the same receiver then returns zero. Its
first call caused the whole change.

The proof separates the primitive count from the method that other
clients see. [DrainProgram.v](../theories/Palladium/DrainProgram.v)
proves that the named body implements
[the effect](../theories/Palladium/DrainProfile.v) of reading the old
count and clearing the row on success. A failure in that first read
leaves the row unchanged. The profile gives the designated receiver
this method and assumes no independent boolean method. Other objects in
this small profile lack a length method.

[DrainOwnership.v](../theories/Palladium/DrainOwnership.v) keeps one
writable row in the runtime. A local owns a root, so `x` and `y` can
refer to the same list without duplicating the right to change it.
Clearing detaches all old edges before releasing them. This primitive
models a release without reentrant finalizers. The proof reuses the
length contract for truth by mapping its result to a boolean and
preserving its complete effect on the heap and pending exception.

[DrainResults.v](../theories/Palladium/DrainResults.v) computes the
effects of the guard and the selected operand.
[DrainTyping.v](../theories/Palladium/DrainTyping.v) uses them in the
typing rules. In `draining_caller_wp` the selected root becomes the
caller's only local. The general
[decision handoff](../theories/Palladium/DecisionCaller.v) requires the
caller's machine token for the delivered world. It propagates a pending
exception directly if selection failed.

[DrainSafety.v](../theories/Palladium/DrainSafety.v) proves operational
safety of the guard and selection from a closed heap.
[DrainCases.v](../theories/Palladium/DrainCases.v) checks aliased
operands, a successful guard returning zero with an empty list, and a
deliberately small count bound that forces the first read to raise.
That last case retains the original self-edge and a live exception.

On the C side [GuardPair.v](../examples/length/GuardPair.v) links the
generated guard through CPython's truth and size dispatchers. The
two dispatchers can choose different slots. The proof recovers the
world after the truth test before doing the second lookup.
[DrainingClient.v](../examples/length/DrainingClient.v) specializes
the two contracts to the same draining method. It also proves that
`client_object_and` and `client_object_or` provide a new reference
which can be passed to `client_length`. The caller keeps the new
reference even if the measurement raises. The proof uses the
dispatcher and promotion bodies and assumes the corresponding table,
method, error and reference-count contracts. The named method and
C implementation share an effect specification. Executing them
together would need a separate interoperability theorem.

[The native cases](../examples/length/check_length.py) use a list
subclass with the same sequence of effects. They check the actual
number of method calls, the result pointer, the self-edge removal
and the net change in reference count for both aliased and distinct
operands.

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
| Install a method that always raises | Exception only | Bounded result or exception |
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

The scalar checker covers copies, callbacks, scalar measurements and
branches, and length, constant and scalar returns. In a scalar body a
reachable item load, handler or explicit raise still needs a manual proof.
[Unreachable.v](../theories/Palladium/Unreachable.v) permits any
well-scoped continuation after an unconditionally raising call.

### Checking the object and scalar frames together

[FrameAnalysis.v](../theories/Palladium/FrameAnalysis.v) computes a
summary of the object-valued callee and analyzes the scalar caller
using that summary. Each local and each known payload entry carries
a Boolean. A true bit proves that the identity is the tracked receiver.
A false bit leaves identity open. The checker follows copies, raw
payload reads, callbacks, [exception handlers](#retrying-an-append) and
`ReturnObject`. A supplied length reader
also enables `BindLength` and branching on saved scalars. A callback that mutates
the tracked object requires proof that its operand is an alias.

| Callee result | What the caller can use |
| --- | --- |
| Known alias of the receiver | Its latest published payload and slot facts |
| Object with unknown identity | A root, inspection, and a bounded or exceptional length in the primitive runtime |
| Always raises | No continuation runs |

A possible exception passes through to the combined report.
[FrameAnalysisExamples.v](../theories/Palladium/FrameAnalysisExamples.v)
includes the following query.

```coq
Compute (frame_report TrackUpdates receiver_items
  (append_and_override TryAppendSelf) named_length).
```

The callee appends the list to itself, loads the new last item, installs
an override through that alias and returns the list. If appending
succeeds the caller measures 7. A failed append skips the caller.
The computed report admits both outcomes and rejects a guarantee of 7
on every run. Using `AppendSelf` proves exactly 7. With `ForgetWrites`
the checker cannot establish the new alias and declines the update.

[FrameFacts.v](../theories/Palladium/FrameFacts.v) relates alias bits
to concrete identities. [ObjectAnalysis.v](../theories/Palladium/ObjectAnalysis.v)
and [ObjectSound.v](../theories/Palladium/ObjectSound.v) reuse the
primitive read and callback proofs. They keep the single payload
permission with the original receiver while each loaded item gets
its own root. [FrameSound.v](../theories/Palladium/FrameSound.v)
constructs a linked typing derivation for every accepted pair.
[FrameAnalysisSafety.v](../theories/Palladium/FrameAnalysisSafety.v)
proves the result and safety of both named frames from an initialized
heap. Its general theorem requires evidence for any supplied alias bits.
The exact-value theorem derives the bits from the actual initial list.

[CallerSound.v](../theories/Palladium/CallerSound.v) separates the
two requirements for invoking a method from the caller. The runtime
can supply a length contract valid for any live receiver. Otherwise
the caller needs evidence such as a published sequence.
[MethodFrames.v](../theories/Palladium/MethodFrames.v) checks both
frames with the same finite method table. An arbitrary returned root
can be inspected, but the checker declines to dispatch a method on it
without evidence for that method's preconditions.

[MethodFrameChecks.v](../theories/Palladium/MethodFrameChecks.v)
uses the [item program](#reading-the-item-just-added) as a callee.
It returns its receiver after a successful append. The table contains
an override that appends once per call and reports 7.

| What the caller does with its result | Inferred scalar |
| --- | --- |
| Restores stored-length dispatch and reads | 3 |
| Calls the override again | 7 |
| Calls the override, restores stored-length dispatch and reads | 4 |
| Allows a class change, calls the effective method, then restores and reads | 3 or 4, or exception 5 |

Changing either append to one that may fail makes the report admit
exception 5. An error in the callee skips the caller entirely. Each
of these examples proves safety and its reported outcome for the
linked named machine starting with two stored items.

### Distinguishing receiver, item and class identities

[Identity.v](../theories/Palladium/Identity.v) supplies a callback
profile with two captured receivers. Both are distinct, rooted and
published at entry. `RequireIdentity Second` succeeds when its operand
has the second receiver's identity. A mismatch raises the reserved
exception, which `TryCall` captures in a fresh local. This is an explicit
guard protocol. It invokes no Python equality method.

[PairAnalysis.v](../theories/Palladium/PairAnalysis.v) tracks both
receivers' counts and slots. A read from a cell with no known aliases
introduces a fresh symbolic origin. The item could be either receiver
or an unrelated object. Copying preserves the origin. A guard refines
every copy. Distinct origins can still denote the same identity.
[IdentityFacts.v](../theories/Palladium/IdentityFacts.v) proves those
rules, including the new local introduced by a failed guard.

[PairExamples.v](../theories/Palladium/PairExamples.v) starts with
lists `a` and `b` of lengths 2 and 1. One program loads `candidate`
from `a`, copies it to `alias`, then tests `candidate` against `b`.
On a match it appends through `alias` and returns the new length of
`b`. On a mismatch it returns the length of `a`. The checker proves
2 in either case. It rejects the unguarded write. A second test
of the alias can use a prior mismatch to rule out a branch.

The class comparison gives the following results when a caller saves
`len(a)`, installs an override returning 7 through `b`, then reads
`len(a)` again.

| Receiver classes | Saved scalar | Fresh scalar |
| --- | --- | --- |
| Shared class | 2 | 7 |
| Different classes | 2 | 2 |

[PairFacts.v](../theories/Palladium/PairFacts.v) separates the effects
on each object's payload and the class slots.
[PairOperations.v](../theories/Palladium/PairOperations.v) and
[PairSound.v](../theories/Palladium/PairSound.v) prove the analysis
sound in Iris. [PairBootstrap.v](../theories/Palladium/PairBootstrap.v)
derives the initial class comparison from the actual headers and
establishes named-program safety with the inferred result. This
profile tracks copies, item reads, identity guards, callbacks,
scalar measurements, zero tests and returns.

### Editing a list with another object

[ListEdits.v](../theories/Palladium/ListEdits.v) supplies four
operations on published lists. `AppendFrom Second` appends the second
receiver to the target list. Insertion adjusts a negative index once
and clips to the range from zero through the current length.
Replacement requires an existing cell at a raw nonnegative index.
Reversal changes the order in place. These operations assume a
successful allocation when needed and deferred deallocation. They
can run without calling a user finalizer during the update.

[EditStorage.v](../theories/Palladium/EditStorage.v) proves the
storage update. Replacement takes a temporary root for the new item
and releases the root for the displaced item. The calculation also
works when both items have the same identity.
[PairEdits.v](../theories/Palladium/PairEdits.v) connects this proof to
the checker. [PairEditExamples.v](../theories/Palladium/PairEditExamples.v)
loads an item, copies it, checks its identity, replaces its old cell
and clears the source list. The copy remains usable for another write.

[EditBatch.v](../theories/Palladium/EditBatch.v) checks the resulting
order as well. `edit_program_safe` proves safety for any finite batch
of these operations starting with two published lists using stored
lengths. The functional evaluator predicts the exit, both ordered
payloads and the corresponding heap records. If replacement fails,
all earlier changes remain and subsequent edits are skipped.
The examples cover cross references, self references, equal-value
replacement and a failed edit after an append.

### Remembering aliases across list edits

[CellAliases.v](../theories/Palladium/CellAliases.v) records only
cells the checker has read or written. Each entry pairs a current
payload index with a local counted from the oldest argument. New
locals leave that offset unchanged. A second read uses the current
facts about the original local, including the result of any intervening
identity test. An append of `b` followed by a read of the appended
cell establishes the alias immediately.

[CellFacts.v](../theories/Palladium/CellFacts.v) proves that each
entry relates equal object identities. [CellEdits.v](../theories/Palladium/CellEdits.v)
proves the rules for updating the sparse entries. An insertion shifts
later indices. Reversal moves entries to their mirrored indices.
Replacement changes one cell and preserves all previously loaded
locals. Clearing removes every entry for that list.
When the checker lacks a count needed to compute a new position,
it discards the corresponding facts.

[CellExamples.v](../theories/Palladium/CellExamples.v) proves several
cases. After reversing a two-item list, a guard on the old first
object justifies a write through a fresh read of index 1. The checker
rejects the same write through a fresh read of index 0. Another
program replaces a cell holding `b` with `a`, appends once through
the old local and once through the reloaded cell, and returns a
length. The final lengths are 3 for `a` and 2 for `b`.

### Extending a list and replacing a slice

[ListTransfer.v](../theories/Palladium/ListTransfer.v) adds two
operations on published list storage. `ExtendFrom Second` appends
every item of the second receiver. `AssignSlice i j source` replaces
a clipped range with the source contents or deletes the range
when the source is absent. Either receiver can provide a list
or tuple as the source. The destination must be a list. Both
lookups use the same pre-call state, so extending a list with
itself copies the original row once.

These are direct storage operations with allocation assumed to
succeed. They use [payload slice bounds](../theories/Runtime/Slices.v),
which clip negative values to zero and treat a reversed range
as an insertion. [TransferStorage.v](../theories/Palladium/TransferStorage.v)
roots each removed occurrence during the update. A separate lemma
returns those roots under the deferred-collection assumption.
[PairTransfers.v](../theories/Palladium/PairTransfers.v) uses this
proof and preserves the other receiver's permission.

[TransferCells.v](../theories/Palladium/TransferCells.v) and
[TransferFacts.v](../theories/Palladium/TransferFacts.v) verify the
checker update. It retains facts about the prefix, copies aliases
from the source and shifts the remaining suffix. The
[examples](../theories/Palladium/TransferExamples.v) use a copied
alias after clearing its source, mutate through the second copy of
a self-extension, and prove that extending a two-item list with a
two-item tuple leaves the tuple length at 2 and the list length at 4.

### Recovering from a failed callback

The paired checker accepts `TryCall` on hooks and edits. It analyzes
the successful continuation with the updated world. An ordinary failed
edit or hook preserves the payloads and class slots. The handler
starts with the old facts, a new exception local and a clear indicator.
The
[ordinary callback rules](../theories/Palladium/CaughtEffects.v)
establish both continuations in Iris.

[Integration examples](../theories/Palladium/CaughtExamples.v) start
a possible append on a two-item list. Both the successful and failed
first steps are possible from the same machine state. Retrying once
with a guaranteed append in the handler proves a final length of 3.
Returning the length directly on either path proves the interval
from 2 to 3 with no pending exception. Another handler uses the
identity established by an earlier completed write.

[Captured exception facts](../theories/Palladium/CaughtFacts.v) follow
the exception local and its copies. The checker rejects an attempt
to raise an arbitrary receiver. `reraise_after_cleanup` proves that a
saved error can be raised after a second callback, whether that
callback succeeds or its error is caught. This profile uses a single
reserved exception object for both failures.

### When a callback raises after changing the list

`MayRaiseAfter f` delegates to operation `f`. After `f` succeeds, the
callback may return normally or signal an exception. If `f` itself
failed, that error is propagated. In either failure case the handler
receives the same reserved exception.

[ExceptionalJoin.v](../theories/Palladium/ExceptionalJoin.v) gives
one proof of the handler for each feasible set of resources.
`TyCases` in [Typing.v](../theories/Palladium/Typing.v) requires both
proofs to use the same code and the same local identities. The running
program has no flag to tell it which case occurred.
[CallbackTiming.v](../theories/Palladium/CallbackTiming.v) connects
the alternatives to the checker.

[TimingExamples.v](../theories/Palladium/TimingExamples.v) compares
two ways of trying an append, starting at length 2. The handler
always appends once more on failure.

| First call | Normal | Early failure | Late failure |
| --- | --- | --- | --- |
| `TryAppendSelf` | 3 | 3 | Impossible |
| `MayRaiseAfter TryAppendSelf` | 3 | 3 | 4 |

`retry_callback_safe` proves safety and the interval from 3 to 4.
Two four-step executions reach the endpoints from the same state.
`no_single_retry_value` uses both executions to rule out a proof
of any constant result. A separate example installs a length override
before raising. The handler sees the new slot through a second
receiver when the objects share a class.

### Supplying a verified callback body

[CallbackRefinement.v](../theories/Palladium/CallbackRefinement.v)
preserves a typing derivation when a caller replaces its callback
table. Every implementation must be enabled wherever the original
action was enabled. Every possible implementation result and
successor world there must satisfy the original relation. The
implementation may resolve an abstract choice.

[CallbackScript.v](../theories/Palladium/CallbackScript.v) builds a
callee from a finite sequence of named primitive calls on one argument.
It requires progress after **every** successful prefix, so an
implementation cannot hide a stuck path behind a successful trace.
`script_adequate` proves safety of the callee, and `script_action_exact`
relates its machine executions to the sequence of primitive outcomes.
The first failure propagates. The return constant 0 stands for unit.

[ImplementedCalls.v](../theories/Palladium/ImplementedCalls.v)
instantiates the callback table for `MayRaiseAfter`. The callee
invokes only primitive hooks. For the append example the emitted body
is equivalent to the following named operations.

```text
try_append_self(x)
may_fail(x)
return 0
```

[CallbackExamples.v](../theories/Palladium/CallbackExamples.v)
exhibits an early error in one step, a late error in two and a normal
return in three. `retry_under_both_implementations` checks the caller
under this body and a shorter body that omits the second call.
The enclosing machine still counts the completed invocation as one
step. The callee proof counts its own steps independently.
This composition does not interleave caller and callee instructions.

### Refining a known implementation

[ResolveLabels.v](../theories/Palladium/ResolveLabels.v) maps the
caller's callback names to proof obligations. The checker runs on
those labels and [ResolvedPair.v](../theories/Palladium/ResolvedPair.v)
retains the original name lookup and lowering. `typed_resolved`
transfers the derivation back to the **original** code and callback
table. Every selected label needs an implementation proof.
[HookLabels.v](../theories/Palladium/HookLabels.v) supplies one for
each of the callback bodies above.

[KnownCallbacks.v](../theories/Palladium/KnownCallbacks.v) proves
an exact result for the direct-return implementation. The same
caller previously had the interval from 3 to 4. Knowing the second
call is absent rules out late failure, so the return is exactly 3.
A concrete late-error trace refutes that stronger specification for
the other implementation. The `external_retry_exact` example calls
`TryGrow` and `Grow` from a separate label type. Their implementation
table supplies the effects needed to prove the result.

### Executing a length method

[SlotProgram.v](../theories/Palladium/SlotProgram.v) gives the selected
length slot its own named code. It copies the receiver and calls a
primitive through that alias. The final instruction reads the stored
length, returns a constant override or invokes a raising callback.
The stored case delegates to the primitive sequence model. [NamedEvaluation.v](../theories/Palladium/NamedEvaluation.v)
proves that these three instructions run safely and that every
completed execution has the stated result and final world.

On normal return the method supplies a scalar before the runtime
checks its sign and upper bound. An override of 7 on a two-element tuple returns 7 even
if the runtime limit is 6. In that case the caller sees an exception.
The example uses one reserved error object for conversion failures.
Converting arbitrary objects through `__index__` remains outside this
profile.

[SlotBinding.v](../theories/Palladium/SlotBinding.v) installs the body
and proves equivalence with the shared Iris length contract. The proof
uses the effective slot in the current world. If the slot is absent
there is no body invocation. A class with `RaisingLength` has a
[method body](../theories/Palladium/SelectedSlot.v) that sets the
pending fault directly. It produces no numeric candidate for conversion.
[RaisingExamples.v](../theories/Palladium/RaisingExamples.v) checks
installation through an alias. Two distinct lists sharing a class
both acquire the raising method. A list of a different class keeps its
own length. A scalar saved before installation still holds its value.

[SlotExamples.v](../theories/Palladium/SlotExamples.v) combines this
implementation with a named callback body, preserving the checked
result of the retry program.

### A length method can change the receiver

[MethodEffect.v](../theories/Palladium/MethodEffect.v) gives a method
one callback followed by a scalar return. The runtime captures the
selected method before the callback. An exception from the callback
skips the return instruction. If the callback succeeds, scalar
conversion runs in its **new** world.
[MethodRules.v](../theories/Palladium/MethodRules.v) carries the
callback's Iris resources through both outcomes. A conversion error
installs a pending root after the callback has finished.

[MethodAppend.v](../theories/Palladium/MethodAppend.v) instantiates
the shared size contract for a list with an override that attempts to
append the receiver to itself. The runtime temporarily takes the full
list permission. It returns a permission describing the current list.
When the override returns a raw `-1`, two executions produce the same
exception.

| Callback outcome | Length method | Caller sees | Final list |
| --- | --- | --- | --- |
| Resize failed | Propagated exception | `Raised 5` | `[4, 4]` |
| Resize succeeded | Returned `-1` | `Raised 5` | `[4, 4, 3]` |

[MethodSwap.v](../theories/Palladium/MethodSwap.v) gives a tuple
subclass a method that installs the stored-length slot on its own
class. The selected method finishes with 7. A second call through an
alias reads 2 from the new slot. The saved scalar remains 7.
[MethodExamples.v](../theories/Palladium/MethodExamples.v) proves
safety from initialized heaps for both examples and gives traces
witnessing both failures above. These programs use their own method
tables.

### Reading the item just added

Consider a list at identity 3 with two elements. The length method
appends its receiver and then returns 7. Here is the body after
installing that method through an alias.

```text
n = len(x)
picked = payload_item(x, 2)
return picked
```

Index 2 is out of bounds at entry. Learning that `n` is 7 would
also be insufficient. [MethodItem.v](../theories/Palladium/MethodItem.v)
uses the method's effect to recover a published row `[4, 4, 3]` on
success. This proves the payload read selects the receiver itself. A
failed append skips the read, preserving `[4, 4]` and exception 5.
`method_item_safe` proves both paths safe from the initial graph when
the length domain includes 7.
[MethodItemTrace.v](../theories/Palladium/MethodItemTrace.v) gives
terminating executions in six and three steps, respectively, counting
the initial copy and installation.

[ObjectMethods.v](../theories/Palladium/ObjectMethods.v) makes the
same test executable. The method analysis supplies its effect to
both checkers. The object checker updates the alias bits at each
payload position and the scalar checker only needs the resulting
count and slot. All these methods return 7 when they succeed.

| Method callback | Result of the item program |
| --- | --- |
| `AppendSelf` | Receiver with three stored items |
| `TryAppendSelf` | Same receiver on success or exception 5 |
| `Keep` or `ClearList` | Exception 5 on every terminating execution |

[ObjectBranch.v](../theories/Palladium/ObjectBranch.v) carries saved
lengths through object-valued frames. An unknown test requires both
branches to check. An always-raising branch contributes a possible
exception and leaves the successful branch's identity intact.
[ObjectMethodSafety.v](../theories/Palladium/ObjectMethodSafety.v)
proves that the resulting report describes the named machine's exit
from an initialized heap.
[ObjectMethodChecks.v](../theories/Palladium/ObjectMethodChecks.v)
checks the table above and a program that measures the same list
before and after clearing it through an alias. The first measurement
still selects the nonzero branch after the clear.

### What a successful read can tell us about dispatch

Suppose a class change leaves the method unknown. One override
appends the receiver, a second clears it, and both return 7.
Primitive dispatch leaves the initial two-item list unchanged.
The same item read now identifies which method ran on every
successful exit.

[DynamicObjects.v](../theories/Palladium/DynamicObjects.v) follows the
continuation separately for each registered method and the fallback.
Only the append branch can read position 2. The other branches can
raise and cannot deliver a value. Consequently
[DynamicObjectChecks.v](../theories/Palladium/DynamicObjectChecks.v)
proves that returning normally identifies the receiver, its
three-element payload and the append override. A caller invoking
that override and then reading stored size can establish 4 on
success. Shadowing the append override with a preserving one
makes a normal return impossible.

If several methods can return the receiver, the checker keeps their
common facts independently. Two branches can agree on count 2 even
when they selected different slots. Two branches can install the
stored-length slot even after making different edits.
[ObjectJoinChecks.v](../theories/Palladium/ObjectJoinChecks.v)
also proves that a caller receiving a known list with an unknown
count and slot can clear it, install stored-length dispatch, and
obtain zero. An unrelated item would lack the required list
permission.

The general [method split](../theories/Palladium/DispatchPaths.v)
covers both scalar and object reports.
[ObjectPaths.v](../theories/Palladium/ObjectPaths.v) proves that the
branch condition can move through the object-return channel.
Use `inspect_object_table` for a finite method table or
`inspect_method_frames` when a caller consumes the object. The
simpler `inspect_object_methods` accepts an arbitrary method selector
when each effective method is already known.

### Checking method effects

The single-receiver checker accepts an implementation-specific
analysis for length. A successful analysis reports both the result
interval and what the caller now knows about the receiver.
`read_correct` in [InferSound.v](../theories/Palladium/InferSound.v)
requires a typing proof that returns the updated permissions.
The primitive model preserves those permissions unchanged.

[MethodInfer.v](../theories/Palladium/MethodInfer.v) checks a
registered method by applying the callback's effects before
examining its scalar result. It rejects an unknown effective slot,
since an unseen implementation could require a list or change its
payload. [MethodSound.v](../theories/Palladium/MethodSound.v)
proves soundness for the table supplied to the checker.

[MethodChecks.v](../theories/Palladium/MethodChecks.v) derives the two
results of the self-replacing method by computation. Another program
calls a method through one alias and reads the stored length through
the other. The inferred result is 2 for a preserving callback, 3 for
an unconditional append and either 3 or an exception for a fallible
append. A counterexample shows why the safety theorem must mention
which method table the checker used.

### When the effective method is unknown

[DynamicMethods.v](../theories/Palladium/DynamicMethods.v) handles a
finite table of registered methods. `inspect_table` checks each
possible method and a fallback covering every unchanged primitive
slot or a missing slot. For a known slot it checks just that entry.
Each method gets its own analysis of the client's continuation with
the method's new payload, slot and result facts. The exit reports
are joined after checking the branches. Repeated unknown calls can
therefore multiply the number of paths.
[DynamicSound.v](../theories/Palladium/DynamicSound.v) uses
`TyCases` to split the Iris evidence according to the current class
map and proves the resulting report sound for the initialized machine.

In [DynamicChecks.v](../theories/Palladium/DynamicChecks.v) a callback
can replace the length slot of a two-item list. One method clears
the list and returns 0. The other appends the list to itself and
returns 1. The client calls through an alias and reinstates stored
length. If the saved answer was zero it returns 2. Otherwise it
measures again. The checker proves a return of **2 or 3**, or an
exception. The branch that measures again excludes the empty list.
[DynamicTrace.v](../theories/Palladium/DynamicTrace.v) gives runs
for each possible exit. It also shows how omitting the append case
would incorrectly exclude 3. The finite table interface proves
coverage automatically.

### Length methods with two receivers

[PairMethods.v](../theories/Palladium/PairMethods.v) applies the same
method table to two receivers. [DispatchPaths.v](../theories/Palladium/DispatchPaths.v)
splits the evidence for each possible slot in both checkers.
[PairMethodSound.v](../theories/Palladium/PairMethodSound.v) proves
that selecting a slot refines both receivers when they share a class.
The method can still write to the selected receiver's own list.

In [PairMethodChecks.v](../theories/Palladium/PairMethodChecks.v) a
method returns 7 and installs a replacement returning 9. A second
receiver sees 9 if it shares the class and its stored length of 1
otherwise. A separate proof loads an item, checks that it is the
second receiver and calls through a copy. The method appends the
receiver to its own list. A later load recovers its identity from the
new cell and measures a length of 2. Without a shared class the method
can be missing on that receiver and the index can be out of bounds.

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

[PairedBody.v](../examples/length/PairedBody.v) connects the same
dispatcher to an execution of the named length method.
`wp_length_body` relates the C result to the conversion of the named
method's raw result. `wp_paired_body` applies it to both routes for
the generated `box_length` slot. The comparison exhibits separate
three-step named executions of the caller and method. The C dispatcher
continues to call the generated C implementation.

[PairedMethod.v](../examples/length/PairedMethod.v) verifies an
effectful generated C slot, `client_append_box_length`. The slot
passes the same receiver twice to `PyList_Append`. On success it
returns 7. On failure it propagates the sentinel and pending error.
`wp_paired_method` matches both paths to the named caller and length
method, including the changed graph. The proof lends the method table
and object header to the append operation while it runs.

[PairedMeasure.v](../examples/length/PairedMeasure.v) continues with
the generated `client_list_size_after_len` wrapper. The proof follows
CPython's size dispatcher and C slot, tests the sentinel, and on
success executes the extracted `PyList_Size` and its helpers. The
direct read checks the list flag and reads the updated `ob_size`.
It returns 3 for a list that started with two items. A failed append
skips the read and leaves the field at 2. The assumed append contract
must update the physical size and logical list together.

[MethodLoan.v](../examples/length/MethodLoan.v) gives a second way to
connect a concrete append implementation. It only requires the append
call on the selected receiver, and passes it the dispatch fields.
The implementation supplies its own postcondition for each world.
The direct read can consume the final size permission, so a proof can
retain stronger array and capacity facts without recovering write
access to `ob_size`.
[MethodGraph.v](../examples/length/MethodGraph.v) adds the logical
update at this boundary. A successful append creates a self-edge.
A failed append keeps the two items and acquires a root for the
pending error. Both proofs preserve the original receiver root.

[PairedSpare.v](../examples/length/PairedSpare.v) discharges this
append obligation with [CPython's extracted
implementation](../implementations/cpython/ListAppend.v) when capacity
exceeds two. The first two cells point to a common item and the third
is writable. The proof follows the saturating low-word increment,
stores the receiver pointer in that third cell, and updates the size.
The two clients return 7 and 3 respectively. Both preserve the original
array address, capacity and first two cells. The initial field and
graph assertions are assumptions. These local proofs do not construct
an entire CPython heap or relate every physical count to logical roots.

[PairedResize.v](../examples/length/PairedResize.v) starts with a
full two-cell array. Success grows capacity to eight, stores the
receiver through the returned array pointer and yields the same 7
or 3 as before. On failure the extracted code rolls back the temporary
reference and returns −1. The proof preserves the old header and
records the pending exception. A temporary increment can reach the
immortality threshold, so the physical low word follows
`rollback_count`. The theorem is parameterized by a resizing contract
that provides the array cell or reports allocation failure.

[PairedBlock.v](../examples/length/PairedBlock.v) specializes that
contract using [ListReallocApi.v](../implementations/cpython/ListReallocApi.v).
It starts with one allocation holding two copies of the same item
pointer. A successful call returns ownership of one block with those
two pointers followed by the receiver. This holds for in-place growth
and relocation. A failed call returns ownership of the original block.
The remaining assumptions include the reallocator contract, an
error-reporting call on failure and the initial field permissions.

[PairedIndex.v](../examples/length/PairedIndex.v) connects the
[post-append read](#reading-the-item-just-added) to the generated
`client_item_after_len` and [CPython's indexed read](../implementations/cpython/ListGet.v).
On success, `PyList_GetItem` reads entry 2 from the current array.
The C result is a **borrowed** receiver pointer. The caller retains
its existing root, the self-edge and the array permissions. Palladium
publishes an **owned** result root. The comparison relates the
identities and final lists and keeps these ownership conventions
separate. Failure returns `NULL` before the read.

[PairedServices.v](../examples/length/PairedServices.v) allocates the
logical graph and uses [ListServices.v](../implementations/cpython/ListServices.v)
for the length, stored size and indexed clients. The generated
`PyMem_Realloc` delegates to the supplied allocator callback. If
allocation fails, `PyErr_NoMemory` takes the first free exception or
the interpreter's emergency object and sets the pending indicator.
The proof requires the initial list, reserve, function table and
allocator permissions. It relates logical error 5 to this failure
path without encoding a C pointer as an integer identity.

The [native fixture](../examples/length/inspect.c) registers this C
slot on a list subclass. The [test](../examples/length/check_length.py)
checks the slot result, the stored length, the self-edges, the borrowed
pointer and propagation of length and indexing errors.
The proofs start after the method table has been installed.

These comparisons require supplied C function entries, a connection
between the pointer and the logical receiver, and permission to read the
relevant fields. The append example needs two handle permissions for
the same pointer and one payload permission. The examples assume the
corresponding method tables have been set up. Executing a callback
across the two machines would need a separate interoperability proof.

### Following CPython's truth dispatch

[PairedTruth.v](../examples/length/PairedTruth.v) proves an equivalence
between a C truth postcondition and an execution of the Palladium
truth program. It also links both [generated clients](../examples/truth/truth.c)
through the [CPython dispatch proof](../implementations/cpython/Truth.v).
The abstract version assumes a correspondence between the current heap
and the selected method, plus specifications for the chosen callbacks.
The correspondence covers the full post-call world on both normal
and exceptional returns. It compares separate executions. A C caller
executing a Palladium callback would require an additional interoperability
theorem.

The concrete example uses a list subclass with two generated methods.
Its length method appends the list to itself and returns 7. The boolean
method [returns the status of the same append](../examples/length/length.c).
On success, status 0 means **false**, even though the list now holds
three elements. Both tests propagate an allocation failure as `-1`.
[TruthAppend.v](../theories/Palladium/TruthAppend.v) proves safety and
the two possible heap outcomes of the corresponding Palladium program.

[TruthFields.v](../examples/length/TruthFields.v) derives CPython's
table reads and singleton pointer validity from concrete header and
method fields. [TruthCallback.v](../examples/length/TruthCallback.v)
uses those fields to select the generated boolean callback. It gets
the header back before the call to `PyList_Append`.
[TruthAllocated.v](../examples/length/TruthAllocated.v) supplies that
operation from [CPython's list and allocator services](../implementations/cpython/ListServices.v).
Spare capacity preserves the block address. Starting full at capacity
two, success grows the block to eight slots. Failure rolls back the
reference count and preserves the old two pointers. The assumptions
include function entries, an ordinary list pointer distinct from the
three singletons, the initial fields, a suitable allocator callback
and a prepared exception reserve.

The [native fixture](../examples/length/inspect.c) registers the two
methods. [The test](../examples/length/check_length.py) observes both
aliases. A separate [full-header probe](../examples/length/probe.c)
forces failure of the selected item block's reallocation, checks
`MemoryError` and retries both operations. It also checks the spare
capacity case. Only the client and fixture are included in the Stable
ABI library.

### Testing before measuring

```python
return len(x) if x else 0
```

For this expression CPython can consult two different length methods.
The [generated C caller](../examples/length/length.c) first invokes
`PyObject_IsTrue`. A zero or negative result returns directly. Only
a positive result calls `PyObject_Size`. The examples install a
sequence length method that appends the receiver to itself and returns
7. The inherited mapping length reads the list's stored count.

| Receiver | Truth test | Ordinary length | Return on success | Final count |
| --- | --- | --- | --- | --- |
| Empty `AppendBox` | Mapping count is zero | Skipped | 0 | 0 |
| Two-item `AppendBox` | Mapping count is two | Appends once | 7 | 3 |
| Two-item `TruthBox` | Boolean method appends and returns false | Skipped | 0 | 3 |

[TruthPriority.v](../theories/Palladium/TruthPriority.v) proves the
execution rule, including the intermediate world passed to the second
method. [SeparateTruth.v](../theories/Palladium/SeparateTruth.v) models
a fixed effective table for truth in the absence of a boolean method.
The [typing rule](../theories/Palladium/SeparateTyping.v) preserves
the separate evidence about ordinary length. The
[checker](../theories/Palladium/DecisionMethod.v) can then run the
ordinary method analysis only on the true branch. In particular,
an empty payload verifies even when that method is unknown.

[TruthPriorityRun.v](../theories/Palladium/TruthPriorityRun.v) and
[TruthPriorityExamples.v](../theories/Palladium/TruthPriorityExamples.v)
establish the first two cases from initialized heaps.
[TruthPriorityBool.v](../theories/Palladium/TruthPriorityBool.v)
establishes the last case without any precondition on the stored
count or ordinary method in the typing derivation. Each successful
append creates a self-edge. A failed allocation leaves the two
original items and a pending exception.

On the C side, [TruthMapping.v](../examples/length/TruthMapping.v)
reads the real list length through the mapping table and returns the
writable size field. [TruthGuarded.v](../examples/length/TruthGuarded.v)
reuses it for sequence dispatch and a possible resize at capacity two.
[TruthComparison.v](../examples/length/TruthComparison.v) links the
boolean case with either spare or full capacity. Neither short-circuit
proof requires code for the skipped size call. The
[probe](../examples/length/probe.c) checks the actual slot pointers
for both classes, forces each allocation failure and retries. The
[Python tests](../examples/length/check_length.py) also exercise
Python-defined callbacks that mutate before raising, checking both
exception identity and the state left by each call.

### Keeping the selected operand in C

The two [clients](../examples/length/length.c) take borrowed `x` and
`y`. Both call `PyObject_IsTrue(x)` once. `client_object_or` returns
a new reference to `x` on true and `y` on false. `client_object_and`
reverses that choice. Neither tests `y` separately. If the test
raises, they return `NULL` without calling `Py_NewRef`.

[PairedSelection.v](../examples/length/PairedSelection.v) proves the
generated bodies against the shared truth and ownership contracts.
Each exit carries the [Palladium execution](#returning-an-operand)
for the same world transition. The C pointer and reference ownership
are additional facts in the C proof. [SelectionDispatch.v](../examples/length/SelectionDispatch.v)
uses CPython's truth dispatcher and reference helpers, assuming a
representation of its slots, their handlers and the count resources.
Two specializations expose the storage used on those paths.

* [SelectionRead.v](../examples/length/SelectionRead.v) follows the
  mapping slot to the stored list size. A fraction of a published row
  suffices. The caller recovers the same row and size cell, both
  argument roots and one extra root for the selected object.
  [SelectionCounts.v](../examples/length/SelectionCounts.v) tracks
  just one physical count cell if the pointers coincide. Saturation
  can leave its bits unchanged. Inferring which operand won from
  the returned pointer requires distinct pointers.
* [SelectionAppend.v](../examples/length/SelectionAppend.v) tests a
  two-item list whose boolean method appends the list itself and
  returns false. The other argument is the repeated item or the
  list itself. [SelectionAfter.v](../examples/length/SelectionAfter.v)
  promotes the selected pointer using its count **after** the append,
  even if the array moved. Allocation failure restores the original
  slots, leaves the pending exception rooted and returns no new root.

These paired proofs establish corresponding outcomes under their
initial representation assumptions. They do not transfer Iris
resources between running C and Palladium machines. The
[native cases](../examples/length/check_length.py) check identity,
the added reference, aliased arguments, callbacks that remove both
list edges and mutation before an exception.

### Two owned tuple projections in C

[PairedTuple.v](../examples/length/PairedTuple.v) pairs
`client_tuple_ref` from [indexed.c](../examples/indexed/indexed.c)
with the [item-returning program](#letting-an-item-outlive-its-tuple).
The generated C client calls CPython's `PyTuple_GetItem` and then
`Py_XNewRef`. [TupleHeap.v](../examples/length/TupleHeap.v) supplies
the physical reads from the tuple feature flag, stored size and one
inline pointer cell per position. A read restores all three resources.
The same item can occupy several positions.

[TupleCall.v](../examples/length/TupleCall.v) proves the in-range
path using those cells and the translated function bodies. This path
needs no exception globals or setter. A miss requires the error
diagnostic and a setter satisfying the reserved-exception profile.
The profile models one pending fault and preserves the graph. A
different setter could allocate a new exception or trigger callbacks.

[TwoProjections.v](../theories/Palladium/TwoProjections.v) sequences
two WPs with the same graph. An input root and a positive read fraction
go to each invocation. A successful first call keeps its item through
the second call. [ProjectionPair.v](../theories/Palladium/ProjectionPair.v)
and [PairEscape.v](../theories/Palladium/PairEscape.v) check the
results and liveness across an optional sweep after both calls.
If the first call returns 5 and the second raises 5, the runtime
reserve, first result and pending exception need three roots of 5.

[TupleTwice.v](../examples/length/TupleTwice.v) sequences two calls
of the generated C client. [TupleCases.v](../examples/length/TupleCases.v)
uses the same tuple `[4, 4, 6, 5]` as the Palladium examples.
Reads at 0 and 1 produce the same non-null pointer and two independent
owned references. The two incoming edges and two retained roots imply
a physical count of at least four. [TupleCounts.v](../examples/length/TupleCounts.v)
keeps this as a lower bound to allow saturation in the pinned build.
Reading position 4 after position 0 returns `NULL` with an exception
pending and the first reference still owned.

The correspondence concerns the graph before collection, the raw signed
index and the result. The C receiver remains borrowed. Palladium consumes
its frame's input root. The set of outside roots at Palladium's optional
collection boundary is an explicit parameter. The comparison does not
run CPython's collector or transfer a live pointer between interpreters.

### Returning an owned object from C

The [Limited API client](../examples/list_pop/list_pop.c) implements
the [relative-index pop method](#resolving-a-negative-index-at-runtime).
It calls `PyList_Size` only for a negative index. It then takes a strong
reference with `PyList_GetItemRef` before requesting a one-item deletion
with `PyList_SetSlice`. A successful deletion transfers that reference
to the caller. On failure the client calls `Py_DecRef` and returns
`NULL` with the exception pending. Both bindings access list storage
directly, including on subclasses.

[Proof.v](../examples/list_pop/Proof.v) verifies the generated client
against these four API contracts. The caller supplies a published list,
consistent payload and size views, a clear indicator, and a way to test
an owned handle for null. The proof handles the entire signed index
range. A successful read establishes that adding 1 to the index is
safe. [Operation.v](../examples/list_pop/Operation.v) retains the
possibility of reentrant cleanup on an error.

Two API-level proofs make use of this result.

- [Shared.v](../examples/list_pop/Shared.v) proves an equivalence of
  Iris postconditions. The C caller retains its receiver and gets an
  owned result or a pending error. Alongside these resources it gets a
  matching named execution using the [same API relations](../examples/list_pop/Method.v),
  with the same result identity and final world.
- [Paired.v](../examples/list_pop/Paired.v) applies the
  [graph safety theorem](../examples/list_pop/GraphExit.v) to that
  execution under [explicit storage assumptions](../examples/list_pop/Graph.v).
  It recovers exact contents, the original slot, heap closure and the
  liveness of the result or error. [Storage.v](../examples/list_pop/Storage.v)
  supplies an instance with deferred collection. The caller’s temporary
  reference protects the item during deletion. On rollback the original
  edge protects it when the client drops the temporary.

In [`wp_self_pop`](../examples/list_pop/Examples.v), object 3 contains
`[4, 6, 3]` and its class reports length 7. On success, index `-1`
returns an owned reference to object 3, now containing `[4, 6]`.
On a resize failure the list still holds all three entries.
The [native checks](../examples/list_pop/check_list_pop.py) exercise
ownership transfer and indexing bounds. A separate
[CPython probe](../examples/list_pop/probe.c) refuses one resize and
checks the restored contents, exception and reference count before
retrying. Only the client uses the Limited API.

#### Linking CPython's list operations

[`wp_linked_pop_method`](../examples/list_pop/LinkedMethod.v) connects
the generated client to the CPython proofs for three of those operations
in a [shared list runtime](../implementations/cpython/ListRuntime.v).

- [`PyList_Size`](../implementations/cpython/ListSizeApi.v) obtains the
  count from the published row and preserves its writable size cell.
- [`PyList_GetItemRef`](../implementations/cpython/ListReadApi.v) retains
  the selected item. Its [count cell](../examples/list_pop/ReadBounds.v)
  supplies the bounds needed for the C pointer test. The
  [index-specific proof](../examples/list_pop/Calls.v) uses CPython's
  original guard whenever the adjusted index is nonnegative. A still
  negative index needs the [unsigned conversion adapter](../implementations/cpython/UnsignedIndex.v)
  because of a [Caesium cast restriction](../implementations/cpython/IndexBounds.v).
- [`Py_DecRef`](../examples/list_pop/Linked.v) consumes the temporary
  on rollback. The [release rule](../implementations/cpython/ListSetRelease.v)
  leaves the exception pending even if the last reference triggers cleanup.

The [one-item deletion](../examples/list_pop/Deletion.v) premise has two
proofs. One specializes the full `PyList_SetSlice` contract. The other
[installs CPython’s deletion code](../examples/list_pop/CPythonSlice.v),
including [shrinking, rollback and clearing](../implementations/cpython/ListSliceApi.v)
and [allocation and exception handling](../implementations/cpython/ListSliceMemory.v).
The [physical client theorems](../examples/list_pop/Physical.v) use this
second route. They require signed allocation sizes, agreement with the
storage model on reads, and a model allowing the actual release and
allocation-failure effects. They also assume the allocator, interpreter
and finalizer services behind the CPython proofs.

[An out-of-range read](../examples/list_pop/LinkedMiss.v) needs only the
read operations and their error services. It returns `NULL` without
calling either deletion or release. For a
[known valid index](../examples/list_pop/Fallible.v), the bounds check
uses the original CPython guard and needs no error setter. Deletion can
still fail.

A supplied [exception interpretation](../theories/Palladium/ErrorMapping.v)
maps the foreign handle to an object identity in the final world. The
[method proof](../examples/list_pop/MappedMethod.v) preserves the step
count and all successful result identities. The C postcondition keeps
the original handle even for a many-to-one interpretation. Recovering
the handle from a mapped exception alone requires injectivity.

The Palladium adequacy proof allocates its own logical resources, while
the C proof uses the caller’s physical handle predicates. Executing one
language inside the other would require a separate interoperability theorem.

#### A checked pop from a physical list

Consider a list with four allocated slots, three occupied by
`[a, y, b]`. Both `1` and `-2` select the middle cell. CPython moves
`b` to its new position and keeps the allocation. With the built-in
length method, the following program returns 2 if `y` is the list
itself, or 1 if `y` is a different list containing only `a`.

```python
return len(xs.pop(-2))
```

[FastShift.v](../examples/list_pop/FastShift.v) checks both signed
indices and both identities. [`wp_position_length`](../examples/list_pop/FastAlias.v)
covers any split `prefix ++ y :: suffix` that satisfies the
[capacity test](../implementations/cpython/ListResizeCheck.v).
Given the concrete list representation, function entries and the
selected method table, it proves the returned C integer, an
[executable report](../theories/Palladium/PopPositionCases.v), and
[Palladium safety and a six-step run](../theories/Palladium/PopPositionSafety.v)
from the same logical world. The two row observations are alternative
loans. The caller can inspect either the shortened source or the
selected list without duplicating mutable permissions when they alias.

- [FastRead.v](../examples/list_pop/FastRead.v) links the successful
  strong read to the generated bounds check. The index must be valid.
  [PopPosition.v](../theories/Palladium/PopPosition.v) proves which
  signed arguments select this occurrence and computes the resulting slice.
- [Hit.v](../examples/list_pop/Hit.v) lends the fetched root to
  [CPython's one-item deletion](../implementations/cpython/ListSliceFastApi.v).
  This root prevents finalization while the old edge is released.
  [`wp_position_owned`](../examples/list_pop/FastPosition.v) returns
  it to the C caller even if the old edge was the only owner.
- The measuring caller subsequently releases that root. Its
  [release proof](../examples/list_pop/FastServices.v) needs an
  outside reference to the selected object for this second decrement.
  The abstract slot table must agree with the built-in entry for the
  selected class. The storage shape alone gives no such guarantee.

These proofs use a [fixed allocation ticket](../implementations/cpython/ListAllocation.v)
for the represented blocks, a signed byte count and at least two initial
items. The post-deletion size must stay in the upper half of the capacity.
The [three tail examples](../examples/list_pop/FastCases.v) also use this
concrete deletion path for a stored length, a raising method and a method
that appends to the list. The C and Palladium machines have separate
executions. The shared state and result relate those executions.

#### When a resize can fail

[`wp_resize_length`](../examples/list_pop/ResizeAlias.v) removes the
fixed-capacity premise. It still requires a valid occurrence and the
selected list’s built-in slot. If the resize fails, the list keeps the
selected item, no method runs, and the postcondition exposes the
original row with the exception pending. If it succeeds, the caller
gets the same pair of alternative row observations as above.

The [checked report](../theories/Palladium/PopPositionSafety.v) gives
safety and an exact characterization of the abstract executions. The
physical proof matches each C outcome to an execution using the
implementation’s effects and an execution of the checked program.
The two executions agree on the steps, logical outcome and final
store. The exception interpretation must map the possible reserve
errors to the checker’s live fault identity. The report allows either
allocation outcome. A particular allocator may exclude one of them.

The [native probe](../examples/list_pop/probe.c) first denies a resize
on `[y, b]` at index `-2`. After clearing the exception it retries the
same operation. When `y` aliases the receiver, the returned length is
1. When `y` is a separate empty list, the result is 0. In both cases
the probe also checks the displaced reference count and the identity
of the remaining item.

#### Retrying the pop before dispatch

The [retrying clients](../examples/list_pop/list_pop.c) make one more
pop attempt after a null result. They clear the pending exception before
that attempt. The length call is outside the handler, so a method that
raises cannot cause a second deletion.

The [C proof](../examples/list_pop/Proof.v) checks each pop against
the list’s current size and contents. It needs evidence that these
views are available again [after cleanup](../examples/list_pop/Retry.v).
The [recovery relation](../theories/Runtime/RetryOnce.v) permits
cleanup to modify the list. If a client needs to select the same
occurrence twice, it must show that recovery restores the relevant
state.

The [Palladium program](../theories/Palladium/RetryPop.v) assumes an
in-bounds index and a deletion failure that restores the original row.
It catches the deletion error in a local. The first fetched item and
the caught error stay rooted while the retry reads the list again.
The C wrapper drops the first temporary and clears the exception
before retrying. The [physical proof](../examples/list_pop/RetryService.v)
uses an outside reference to protect the selected item and establishes
that these releases preserve the list. It allows CPython’s private
reserve of memory errors to change.

[ClearReserve.v](../examples/list_pop/ClearReserve.v) follows
`PyErr_Clear` through thread lookup, clearing the pending field and
decrementing the exception’s count. The caller supplies the upper
word of the fallback exception’s count for the full-width read.
Decrementing that immortal fallback preserves it. If a mortal reserve
object reaches zero, the proof gives its fields and zero count to an
assumed recycling service. That service can update the reserve and
must preserve the caller’s framed list resources.

| Path | Steps to return from the pop | Steps including delivery and any length call |
| --- | --- | --- |
| First attempt commits | 4 | 6 |
| First rolls back, second commits | 7 | 9 |
| Both attempts roll back | 5 | 6 |

[ReturnTrace.v](../theories/Palladium/ReturnTrace.v) counts the read,
call, exception capture and publication steps. [RetryTrace.v](../theories/Palladium/RetryTrace.v)
proves the table and equality of possible results and stores with one
attempt under the abstract nondeterministic model. The
[typing proof](../theories/Palladium/RetryBehavior.v) uses the same
[executable report](../theories/Palladium/PopCases.v) as a single pop.
[RetryExamples.v](../theories/Palladium/RetryExamples.v) includes both
a missing slot and an installed raising method. In either case,
dispatch after a first-attempt commit and two failed deletions both
take six steps and raise the same fault. The states of the receiver
still differ.

[Replay.v](../theories/Palladium/Replay.v) derives the schedule from
the read and update relations. It only needs a successful initial read
to place the handler correctly. The first failed update may change the
world. [ForeignReplay.v](../theories/Palladium/ForeignReplay.v)
interprets each error at the end of its own attempt and relates this
schedule to the linked Palladium execution. The
[consuming C client](../examples/list_pop/RetryCall.v) uses the
same schedule and invokes the slot on the committed state.

[RetryChecked.v](../examples/list_pop/RetryChecked.v) proves that
the two Palladium executions agree on the result, store and step count.
On a commit it also supplies an execution of the selected named slot.
That body’s three internal steps are counted separately from dispatch
in the caller. The theorem covers a method that preserves the graph
and agrees with its declared result on the selected object after
deletion.

For [stored length](../examples/list_pop/RetryAlias.v),
[RetryTrial.v](../examples/list_pop/RetryTrial.v) specializes the proof
to `x = [y, b]` and index `-2`. Measuring the removed item returns 1
when `y is x` and 0 when `y` is a separate empty list. Two failed
deletions leave the original row and the final exception pointer.
The two models use the same abstract fault for every reserve handle.

For a [raising slot](../examples/list_pop/RetryRejected.v), every path
returns `-1` with `MemoryError`. The proof distinguishes the rollback
from a failed measurement using the published row. The committed
branch includes the execution of `RaisingLength` alongside the
generated C method's call to `PyErr_NoMemory`.

The [native tests](../examples/list_pop/check_list_pop.py) include a
Python method that raises `MemoryError` after removal. The
[allocator probe](../examples/list_pop/probe.c) checks both identities,
both ownership paths and the failing C slot with zero, one or two
forced resize failures.

#### When length raises after deletion

Consider the [second client](../examples/list_pop/list_pop.c) on a list
`x = [x, b]` whose length method always raises `MemoryError`. It calls
`client_list_pop(x, -2)`, measures the returned object with
`PyObject_Size`, then releases it. The [embedded test](../examples/list_pop/probe.c)
refuses one resize, checks the error, clears it and retries the same call.

| Operation that fails | Result | Physical list | Change in references to x |
| --- | --- | --- | --- |
| Resizing during deletion | `-1` with `MemoryError` | Restored to `[x, b]` | 0 |
| Length method after deletion | `-1` with `MemoryError` | Shortened to `[b]` | −1 |

[`wp_same_error`](../examples/list_pop/MixedError.v) proves both possible
outcomes for one call. The [slice model](../examples/list_pop/ReserveModel.v)
accounts for the reserved exception and the release of one reference.
The [deletion proof](../examples/list_pop/ResizeTrace.v) and
[method execution](../examples/list_pop/ResizeMethod.v) separate a
three-step rollback from a six-step execution that reaches the slot.
[The C proof](../examples/list_pop/ResizeCall.v) preserves the pending
exception handle. Its slot-specific corollary opens the matching array
for inspection. Equal exception classes do not imply identical exception objects.

A separate [three-item case](../examples/list_pop/CommittedError.v)
starts with `[a, b, x]` and uses a [successful tail deletion](../examples/list_pop/DeleteTail.v).
The [strong read](../examples/list_pop/LastItem.v) retains `x`. In both
examples CPython's size dispatcher reads the sequence table and selects
the [generated failing slot](../examples/list_pop/RejectedLength.v).
That slot invokes `PyErr_NoMemory`, whose
[reserve proof](../implementations/cpython/ReserveHeap.v) supplies a
preallocated exception or the interpreter's fallback. An
[independent strong reference](../examples/list_pop/Protected.v)
to the receiver prevents finalization when the caller releases its temporary.
In the three-item case the postcondition [opens the physical row](../examples/list_pop/Observation.v)
with size two, both stored pointers and the pending error. The caller
can restore these resources to close the runtime.

Selecting the [built-in slot](../examples/list_pop/BuiltIn.v) in the
[same caller](../examples/list_pop/SelfMeasurement.v) returns `2` with a
clear indicator. [The CPython proof](../implementations/cpython/ListLength.v)
follows `list_length`, `PyList_GET_SIZE` and `Py_SIZE`, preserving write
access to the size cell. [CommittedRun.v](../examples/list_pop/CommittedRun.v)
records a six-step Palladium execution for either slot. The first five
steps read, delete, return and deliver the object. The sixth observes
the slot result. These witnesses use the same three starting identities,
a storage model permitting the deletion and a nonfinal release of the
removed edge. The mapping to logical exception identities is supplied
by the binding.

A third [slot](../examples/list_pop/AppendSlot.v) appends the list to
itself and returns `7`. The [combined proof](../examples/list_pop/CommittedAppend.v)
recovers the starting heap and also records the two-item state seen by
the method. It links to the [C slot](../examples/length/length.c) and
[CPython's spare-capacity append](../examples/list_pop/Reappend.v).
The proof uses a [32-byte item allocation](../implementations/cpython/ListAllocation.v)
that holds four pointers, so the append needs no resize. The temporary
root survives the mutation and the new self-edge survives its release.
The [native check](../examples/list_pop/check_list_pop.py) also exercises
a Python callback that raises after restoring the edge. Passing
`./length.so` as the second library argument runs the generated C slot
and caller together for 100 iterations.

For arbitrary items the [general C proof](../examples/list_pop/Proof.v)
permits reentry during [measurement and release](../examples/list_pop/UseResult.v).
The [linked version](../examples/list_pop/LinkedLength.v) needs a
measurement proof only for reachable results. The
[postcondition equivalence](../examples/list_pop/MeasuredMethod.v)
connects the result to a Palladium run, while keeping the concrete
error handle. [ForeignMeasurement.v](../theories/Palladium/ForeignMeasurement.v)
interprets this handle at the end of measurement. Final release may
change the world again. In the reverse direction a completed Palladium
measurement needs a possible release transition to describe a completed
foreign call.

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

The expression frontend accepts a finite syntax tree. It does not
parse Python source. [The shared stack](interop.md#the-shared-stack)
executes nested and recursive calls with explicit suspended frames.
Ordinary operations such as a descriptor getter can still summarize
an entire effect, including any changes before an exception. The
binding supplies its representation of native code and memory.

The older scalar machine models one synchronous frame. Its callback
step summarizes a completed invocation, and a separately verified
named body can supply the relation. Its instruction bound counts
each callback, length action or truth test as one step. It gives
no bound on the implementation's work within an operation, or on
recursive calls in the shared stack.

These examples use deferred collection. An implementation that runs
finalizers when a temporary is released must account for their effects.
Neither machine models thread interleaving inside an atomic operation.
