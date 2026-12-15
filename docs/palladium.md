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

## Machine and proofs

1. [Language.v](../theories/Palladium/Language.v) defines the instructions
   and their transitions independently of the types. A runtime model
   supplies a callback relation and length dispatch through
   [Runtime.Length](../theories/Runtime/Length.v). Every running instruction
   requires a clear exception indicator. A raised result terminates the
   frame with the corresponding pending exception. Missing locals and
   calls without any possible successor are stuck.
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
   `typed_sound` proof derives a WP and releases all local roots on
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

## Scope

This fragment models one synchronous frame. A callback step summarizes
a completed invocation through its relation. The machine has no Python
source parser, callback body interpreter, thread interleaving within
an operation or ABI-specific value layout. The examples use deferred
collection and a single reserved error object. The adequacy theorem
establishes safety and a postcondition on completed executions. It
makes no general termination claim.
