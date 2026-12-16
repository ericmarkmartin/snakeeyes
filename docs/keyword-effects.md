# Keyword comparisons can invalidate earlier outputs

`PyArg_ParseTupleAndKeywords` can succeed after a keyword comparison
destroys a value it has already written to the caller. This is possible
even with only `O` format units. The output slots contain borrowed
addresses. A caller that intends to use one needs evidence that the
object is still alive at the same address.

The [dynamic contract](../theories/Iris/KeywordAPI.v) covers valid
tuple and optional dictionary inputs to both the direct and
`PyArg_VaParseTupleAndKeywords` entries. The existing
[stable profile](parse-args.md#keywords) remains available when
comparisons are inert. Both profiles accept at most eight object units,
the fixed cleanup capacity in the pinned interpreter.

## Saved counts and temporary roots

[CPython 3.13.15](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L1487-L1789)
saves the dictionary size before the first conversion. A dictionary
lookup can run a comparison on a user-defined key. The comparison
may change the dictionary, observe earlier initialized outputs, or
raise. A hit decrements the saved counter. The parser never recomputes
that counter from the new dictionary.

* [KeywordFormat](../theories/Runtime/KeywordFormat.v) decodes required,
  optional and keyword-only `O` units. It proves both directions of the
  format relation, including suffixes introduced by `:` or `;`.
* [KeywordCode](../theories/Runtime/KeywordCode.v) prepares a decision
  tree from the initial positional tuple, parameter names and saved
  count. The output capacity proof covers every path through this tree.
  A positive residual count triggers duplicate checks against the
  current dictionary before the final diagnostic.
* [KeywordFlow](../theories/Runtime/KeywordFlow.v) runs the tree with
  relational lookup, release and diagnostic effects. A positional read
  or a lookup hit supplies a temporary root. The parser writes the
  borrowed address while that root is held, then immediately releases
  it. A duplicate check drops its own temporary without a store.
  Each written identity is paired with the world of the actual write.
  A skipped cell keeps its prior bytes, as does the entire untouched tail.
* [KeywordRun](../theories/Runtime/KeywordRun.v) proves a deterministic
  implementation correct in both directions. For a stable dictionary,
  [KeywordStable](../theories/Runtime/KeywordStable.v) recovers
  `ParseKeywords.arrange` for every lookup-failure countdown. The
  `stable_parse` theorem connects the two relations for valid inputs
  after lifting the diagnostic through `ParseArgs.complete`.
  This specialization uses a private list of unconsumed entries.
  Consuming one leaves the caller's dictionary unchanged.

## Executing the contracts

The [Iris interpreter](../theories/Iris/KeywordCode.v) composes
independent bindings for each parser operation. Its
[proof](../theories/Iris/KeywordFlow.v) lends callbacks the output cells
for the processed prefix and the untouched suffix. Callbacks must
restore those words. The contract allows observation of initialized
cells and gives no interpretation to uninitialized bytes.

The [graph implementation](../theories/Iris/KeywordClients.v) reads
a tuple payload, decodes the format and captures the initial number of
rows. It proves the direct and copied cursor contracts. The cursor
supplies the actual destinations and is still active on return.
The [graph state](../theories/Iris/KeywordHeap.v) distinguishes a
temporary root during conversion from a pending exception. Its exact
multiset contains the caller's reserved roots and at most one extra
reference. Each [primitive update](../theories/Iris/KeywordEdit.v)
justifies its change to that multiset, the dictionary edges, or a
caller-owned output word.

The cases below use one positional argument `x` with the format
`O|OO` and names `x`, `y`, `z`. The [executable examples](../theories/Runtime/KeywordEdit.v)
also specify the order of stores, comparisons and releases.

| Initial keywords | Comparison action | Final output words | Result |
| --- | --- | --- | --- |
| y | Insert z while matching y | x, y, untouched | Success, saved count reaches zero |
| y, z | Delete y while matching z | x, stale y, z | Success |
| y, z | Delete y then raise while matching z | x, stale y, untouched | Lookup exception |
| y, z | Insert x and decline the z match | x, y, untouched | Duplicate argument |
| y, z | Insert x and accept the z match | x, y, z | Success, no duplicate check |

A sixth example uses `OO` and a non-string key that hashes and compares
equal to `"y"`. The parser consumes the only keyword and succeeds
without reaching the check that rejects non-string leftovers.

The theorem `retired_during_parse` starts from a fresh closed graph.
Only the dictionary owns the earlier value. Removing that edge after
its temporary is dropped makes retirement possible before the parser
returns. The proof recovers both the retirement fact and the unchanged
address word. [Native tests](../examples/parse_keywords/check_parse_keywords.py)
observe immediate destruction with a weak reference and inspect
output addresses without dereferencing a stale pointer.

## Keeping the second output

The [retaining client](../examples/parse_keywords/parse_keywords.c)
uses `OO|O`. It returns null immediately on failure. On success it
loads the second output and calls `Py_XNewRef` to return a strong
reference. A required argument guarantees a write, but a write alone
does not guarantee a live referent.

The [proof](../examples/parse_keywords/Pinned.v) rules out the
unprotected removal case for this client. With an independent owner,
the caller's root keeps the value alive through the comparison. The
same [interpreter and graph update rules](../theories/Iris/KeywordGraph.v)
apply to both examples. The [retained case](../theories/Iris/KeywordPin.v)
uses a different fixed multiset, which contains the independent root.
Dropping it after success still leaves the new result's root. Releasing
the result retires the value. If the comparison raised, the release of
the independent root already retires the value while preserving the
pending exception.

[KeywordExport](../theories/Iris/KeywordExport.v) hides any additional
caller roots and proves that the parser and promotion contracts can use
one runtime resource. Its `via_contracts` proof reads the second output
only after successful parsing. Native checks exercise both paths and
release the returned reference explicitly.

## C boundary and scope

The [Caesium binding](../theories/CAPI/KeywordFlow.v) returns a C
integer and the exception state, with each slot containing the address
valid when it was written. Its `wp_current` rule allows loading a
particular slot as a borrow once its liveness, non-nullness and address
stability have been established independently. The
[generated wrappers](../examples/parse_keywords/Dynamic.v) use the
same language-independent contract as the logical implementation.

These are conditional C client proofs and an executable logical graph
implementation. Verification of the corresponding CPython C parser,
its hash table algorithms and the physical cursor representation
remain separate. The example comparisons specialize the lookup
contract to chosen outcomes. Key construction failures, suggestion
generation and formatting of error messages are abstract effects in
the general contract. The grammar here covers object outputs only.
