# Dictionary traversal and merge

## Cursors

[DictWalk.v](../theories/Runtime/DictWalk.v) relates physical positions to
the ordered entries used by the collection contracts. The table can have
deleted cells between live entries. A successful call moves past the next
live pair. Its position strictly increases, and the remaining projection
loses exactly its first element. Exhaustion leaves the position and both
output slots unchanged. A caller can omit either output with NULL.

The [counting client](../examples/dict_walk/Proof.v) starts at zero. Its
loop invariant states that the count plus the length of the remaining
projection equals the original number of live entries. This gives a
strict bound before each signed increment. A second client reads a
borrowed value only on success and immediately retains it. The proof
requires a dictionary, distinct writable slots for requested outputs,
and a table size representable as `Py_ssize_t`. Traversing a changing
key set needs a separate argument. Values can change between calls
as long as the binding supplies the current view and stable positions.

`PyArg_ValidateKeywordArguments` checks the keys of that same live
projection. Success returns 1. Failure returns 0 with a pending error.
`PyDictProxy_New` checks the mapping protocol and excludes list and
tuple families. Its result holds a reference to the original mapping,
so later writes to that mapping are observable.

## Merging

[DictMerge.v](../theories/Runtime/DictMerge.v) separates three routes.

- A dictionary with the built-in iterator uses storage directly. Self
  merge and a merge from an empty dictionary are no-ops. Hash reuse,
  cloning, resizing, mutation detection and other bulk effects remain
  obligations of the runtime's `bulk` relation.
- Other mappings produce keys first. With replacements disabled, a
  membership hit skips the source lookup. A miss still permits a
  callback to modify the destination before the unconditional write.
- A pair source is iterated directly. Each element goes through
  `PySequence_Fast` and an arity check. The error relations retain the
  failing element's position. With replacements disabled this route
  uses a single set-default operation.

The two iterative routes account for temporary references on failure
and success, including their release order. A later error can leave a
prefix of writes in place. Finalizers can change that state further.
For stable keys, `replay_success` derives a fold over completed writes
from local conditions on the iterator, cleanup and each application.
The fold preserves equal resident key identities and insertion order.

The [layering client](../examples/dict_merge/dict_merge.c) fills missing
entries from a stream of defaults. It applies explicit mapping changes
only after the stream succeeds. [Its proof](../examples/dict_merge/Proof.v)
uses the state after all cleanup from the first call as the input to the
second. The native tests include a finalizer that observes a committed
replacement and recursively updates the same dictionary.
