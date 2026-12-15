# Reusing a temporary with the same key

The generated `client_fast_twice` borrows an input and an error-message
string, calls `PySequence_Fast`, then calls it again on the first result.
A null first result takes the early return. On the other branch the
client saves the second result, decrements the temporary and returns the
saved value.

## Shared reasoning

`Runtime/KeyedTemporary.v` describes this pattern for any two keyed
operations. The first can fail before producing a reference. The second
borrows the returned object and the same key. Cleanup consumes the
temporary and may change the world while preserving the pending error.
In particular, an exceptional second call still runs cleanup.

`Iris/KeyedTemporary.v` threads the key's resources through both calls.
The temporary loan gives the second call a receiver and returns the
ownership required for cleanup. The two owned occurrences can denote the
same object. `CAPI/KeyedTemporary.v` instantiates the rule at the
Caesium call and return values. It shares the branch, save and reload
proofs in `CAPI/WithTemporary.v` with clients whose first call is unary.

## Applying the rule to fast conversion

A successful first conversion returns an exact list or tuple, including
when it had to iterate. The second call consequently takes the identity
branch and publishes another owned reference. `fast_twice` characterizes
all outcomes, including worlds changed by cleanup. The stronger
`wp_fast_twice_spec` in `examples/sequence/Repeated.v` gives the generated
client the original `fast_spec` under an explicit assumption that dropping
a spare reference to an exact result leaves the modeled world unchanged.
The exact first-call failure proof needs no such assumption.

The same file specializes the proof to an available array builder over a
finite iterator and recovers the entire input in order. The separate
`Iris/RepeatedFast.v` realization spends one of two roots for the same
identity, preserves the other one and returns the interpreter's account
with its retained occurrences. This is an implementation over the finite
logical model. The generated C proof is conditional on the API contracts.

The native sequence checks run both clients on aliased lists and tuples,
iterators, and failures during acquisition and iteration. They check
reference counts and the exception reported to the caller.
