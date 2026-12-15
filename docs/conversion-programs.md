# Executing a conversion on reserved objects

`Runtime.ConversionProgram` takes functions describing iterator opening,
exception classification, list construction and reference release. It
computes the exact answer and final world of the shared list conversion.
An independent diagnostic supplies the replacement exception and its
world. A shape obligation checks every returned list after releasing its
iterator.

`Runtime.ConversionDispatch` instantiates this evaluator for
[fast conversion](fast-sequence.md) and
[mapping methods](mapping-methods.md). Both proofs relate the computed
answer to the API contract in both directions. A mapping using built-in
dictionary storage delegates to that separate branch.

The realizations in `Iris.FastProgram` and `Iris.MappingProgram` execute
these same programs on a closed pool with an exclusive state cell,
a pending exception root and a list of retained object occurrences.
`Iris.ExchangeOperation` supplies the smaller primitive bindings.
`Iris.ConversionProgram` leaves a separate proof obligation for the
list service, allowing its implementation to reason about each iterator
call, resize and transfer individually.

The update theorems return a distinct owned root on success. The input
root also survives, including when the fast path or a mapping method
returns that same object. The logical message here is a sequence of
integer-valued bytes. The C binding provides its separate memory rule.

This executable profile assumes that every object identity of the chosen
type is already live in the pool. The occurrence list records the
references retained by the world. Modeling fresh allocation, collection,
and raw storage layout in an implementation requires additional proofs.


## Nested list worker

`ConversionExample` connects the outer programs to the
[finite array worker](array-execution.md), using its computed answer
and its Iris proof for every list construction. The sequence profile
observes the latest completed list or tuple for its exact-type test.
The mapping proof assumes a non-exact receiver.

`Iris.ConversionCases` checks several sources of aliasing and reentry.

- The raw mapping result and both iterators can be the same object.
  A stored occurrence of that iterator still owns a root after all
  three temporaries have been released.
- Releasing the raw values result can prepend the mapping itself to
  the iterator input. The result then owns a reference to the source
  in addition to the caller's original handle.
- A diagnostic can fail while replacing an acquisition error. The
  release service independently records a reference to the new pending
  exception.
- A second fast conversion of a newly constructed list takes the
  exact-type branch and gives a second root for the returned list.

The diagnostic and release functions here are chosen test behaviors
for the abstract runtime. The generated C client proofs are in
`examples/collections/Converted.v` and `examples/sequence/Conversion.v`.
