# Keyword conversion and cleanup under reentry

Consider a call with one positional buffer, an omitted optional object,
and a keyword named `z` whose truth value goes into an integer. With
`s*|O$p` the following order matters.

1. The parser registers a release for the buffer. It leaves the optional
   object's output alone.
2. The truth method of `z` deletes its own dictionary entry. The parser's
   temporary keeps it alive until after the integer has been written.
3. Releasing that temporary can now run a finalizer. The finalizer sees
   the new integer and a live buffer. It can replace every keyword.
4. If the saved count requires another check, the parser looks for the
   positional name in the resulting dictionary. Such a lookup can itself
   run a comparison, change the dictionary, or raise.
5. Success transfers the live export to the caller. Failure releases it
   with the exception pending. A successfully written integer stays
   written either way.

The key distinction is between the local counter and the live dictionary.
With one starting keyword, consuming `z` exhausts the counter. A newly
inserted duplicate can then go undetected. With two starting keywords,
consuming `z` leaves one outstanding. Clearing the dictionary can still
lead to a keyword error. These are behaviors of
[CPython 3.13.15's keyword parser](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L1627-L1771).

## The contract

[KeywordScan](../theories/Runtime/KeywordScan.v) interprets the
[decision tree](keyword-effects.md#saved-counts-and-temporary-roots)
with the same format units and cleanup queue as positional
[ParseUnits](../theories/Runtime/ParseUnits.v). It checks a converter's
precondition at the point of use, after any preceding lookups and
releases. A failed converter can report a partial write. Its own
temporary is released with the exception pending before the queue
of earlier successful conversions runs.

The [Iris interpreter](../theories/Iris/KeywordMachine.v) distinguishes
logical identities from temporary handles. A conversion that registers
cleanup produces a linear receipt. The
[implementation rule](../theories/Iris/KeywordRollback.v) lends the
already visited prefix, including those receipts, and the unused suffix
to conversions, lookups, diagnostics and releases. All must return both.
On success the parser commits. On failure it consumes the registered
receipts in format order. `framed_visit` admits the earlier positional
converter rule when a converter uses just its own destination.

[KeywordMixed](../theories/Iris/KeywordMixed.v) composes this with a
header reader. The tuple and dictionary loans travel in the runtime
state throughout scanning and rollback. `implement_mixed` proves the
entry contract from primitive services. `realize_implementation`
transfers realizability from those services. The
[Caesium projection](../theories/CAPI/KeywordMixed.v) checks the actual
argument shape for both the variadic and typed `va_list` entry points.

This profile assumes a valid tuple, a dictionary or null, and a flat
well-formed format of up to eight units. It models converters that have
installed an exception on failure. A converter returning only a diagnostic
message would need to postpone raising it until after argument release.
The interpreter is a contract implementation. A proof of the full
`getargs.c` body would additionally have to justify its primitives.

## Checking a client

[KeywordSteps](../theories/Runtime/KeywordSteps.v) gives exact reduction
rules for individual paths. They establish existence and uniqueness from
the operations actually reached. [KeywordRollback](../theories/Runtime/KeywordRollback.v)
composes a positional registration, a skipped parameter, a predicate and
the late checks. [PinnedRollback](../theories/Runtime/PinnedRollback.v)
connects those steps to real buffer export and truth relations, for both
`s*|O$p` and `s*|O!$p`. A failed truth test preserves the old integer
and bypasses the duplicate pass entirely.

[Dynamic](../examples/parse_sparse/Dynamic.v) proves the generated
forwarders against the new contract and specializes them to the
three-output paths. Its postcondition gives the corresponding buffer
state, original optional word, exact predicate state, status and pending
exception. The cursor proof returns the typed cursor loan as well.

The [native checks](../examples/parse_sparse/check_parse_sparse.py)
exercise both formats and both entry points. The finalizer inserts a
duplicate after exhaustion, clears the dictionary, installs a duplicate
with a positive count, installs an unknown or non-string name, or
installs a key whose later comparison raises. The tests record the
value and export seen during truth testing, finalization and comparison.
They check that exactly one release occurs, on rollback or by the
successful caller, and that the exporter can then resize.

## Running the finalizer against an object graph

The [deterministic evaluator](../theories/Runtime/KeywordEvaluate.v)
computes the conversion trace, rollback, final state, and converter
preconditions along the actual path. For a well-shaped call its result
is equivalent to the scan relation. The
[Iris engine](../theories/Iris/KeywordEvaluate.v) implements the same
steps given six primitive resource updates.

[KeywordFinalizer](../theories/Runtime/KeywordFinalizer.v) fixes the
six dictionary changes from the native tests. It computes a complete
event sequence and the pending result for each one. During truth
testing the [object graph](../theories/Runtime/KeywordFrames.v) loses
its only edge to the predicate. A separate root still keeps the
predicate alive. The [Iris transitions](../theories/Iris/KeywordFrames.v)
drop that root after storing the flag, install the new dictionary rows
and prove that no root or incoming edge prevents retirement.

In [retired_after_truth](../theories/Iris/KeywordFinalizer.v) the graph
and three exclusive output cells are allocated under fresh names.
The resulting state retains the caller's roots, evidence of retirement,
the untouched middle cell and the written flag. The successful export
cell owns a provider root. Rollback consumes that root in the five
error cases and leaves the exception rooted. The model records Python
callbacks as changes of state. Its graph profile covers the exporter,
skipped object and successful truth conversion used in those tests.

## From the format string to the entry point

The [shape reader](../theories/Runtime/KeywordShape.v) preserves
`|` and `$` and reduces ordinary units to the object format. A
unit-specific proof checks that the whole spelling contributes exactly
one argument, including modifiers such as the `*` in `s*`. The reader
preserves any suffix after `:` or `;`. It recovers the pattern under
the existing format-validity premise. It cannot check a raw variadic
argument list by itself.

[KeywordReader](../theories/Iris/KeywordReader.v) combines this reader
with the deterministic engine. External handles can differ from the
interpreter's temporary handles. The proof carries both external
receiver loans through all six primitive updates. In
[live_call](../theories/Iris/KeywordParticipant.v), those loans come
from the graph's own tuple and dictionary roots. The proof reads the
tuple from the graph, counts the initial dictionary entries, runs the
entry point at the supplied valid format and recovers the roots.

[Participant](../examples/parse_sparse/Participant.v) specializes the
generated direct and `va_list` C clients to the same engine and six
scenarios for `s*|O$p`. The C entry assumption interprets outputs
using physical slots. The successful case returns an export ticket,
descriptor fields and a provider root. The five failure cases return
a cleared descriptor. Each result also includes the exact stored
integer, the untouched optional word, evidence that the predicate
was retired and the graph after the call. This establishes the
conditional client proof separately from the logical implementation
with ghost cells. Relating the physical parser to that implementation
would require a further proof of the C entry assumption.

## Compatibility with stable keyword lookup

[KeywordSchedule](../theories/Runtime/KeywordSchedule.v) gives the
mixed interpreter a private list of remaining entries and an optional
lookup failure index. Each successful conversion can change the public
world, while the private cursor stays unchanged. Releasing an argument
has no observable effect in this specialization. A later diagnostic
runs in the world reached by earlier conversions.

[SchedulePrefix](../theories/Runtime/SchedulePrefix.v) peels off a
single destination in the existing masked schedule. It proves that
an earlier failure leaves the unvisited suffix intact even when the
plan contained holes. The [equivalence](../theories/Runtime/KeywordStableMixed.v)
covers successful calls, invalid containers, lookup failures, converter
exceptions, partial writes and ordered rollback. It also identifies
the converter safety preconditions on every permitted path.

[contract_exact](../theories/Iris/KeywordStableMixed.v) proves both
directions of the Iris contract equivalence. A header can choose a
permitted failure index and keep it private during scanning.
`implement_stable` recovers the existing sparse entry contract from
this initialization and the shared mixed interpreter. Existing stable
clients need no additional premises.

## Saving the return value before release

[client_sparse_consume](../examples/parse_sparse/parse_sparse.c) copies
the integer into a local on success, calls `PyBuffer_Release`, then
returns the copy. On failure it returns -1 with the parser's exception
pending. In all six scenarios above,
[single_release](../theories/Runtime/KeywordConsumer.v) counts exactly
one release in the combined history. Either rollback disposed the
ticket or the client did.

The generic [consume](../theories/Iris/KeywordConsumer.v) binding
accepts a parser, a read and a disposal service. The read returns a
separate logical value. The disposal service receives both original
cells, consumes the exporter root and can write a different integer.
`run_client` proves the resulting value, slots and world. The theorem
`consume_fresh` realizes this call using a fresh heap and recovers all
original roots.

The [C proof](../examples/parse_sparse/Saved.v) uses the generated
body, the physical parser contract and the buffer release contract.
The flag cell is part of the state lent to release. The service gets
the provider root as part of its ticket. The callback profile on the
successful path writes a caller-specified representable integer while
the client returns 1. The failure paths leave the flag at 1 and the
descriptor cleared. In the [native test](../examples/parse_sparse/check_parse_sparse.py)
the release callback overwrites 1 with 91.

## When the predicate is omitted

The [omission rule](../theories/Runtime/KeywordOmission.v) distinguishes
a null keyword handle from an empty dictionary. Both skip the remaining
slots when the reader reports zero entries. With the null handle even
a nonempty dictionary elsewhere in the graph is irrelevant.

[InitialSlots](../theories/Iris/InitialSlots.v) interprets dispositions
relative to the actual contents of a destination. A skip preserves the
old value. A converter can replace it, leave a partial write or restore
it when returning a refusal. This distinction lets the
[graph client](../theories/Iris/KeywordOmission.v) load a known integer
from a slot the parser never touched.

[wp_default](../examples/parse_sparse/Omission.v) needs an initialized
integer, returns that value and leaves the release callback's write in
the original cell. For a supplied dictionary the entry assumption is
definitionally the same as in the six paths above. The native tests
exercise null and empty keyword arguments with defaults 17, 0, -1 and
both 32-bit limits. In particular -1 succeeds with no pending exception.

## Distinguishing two returns of -1

`client_sparse_checked` calls the consumer and inspects
`PyErr_Occurred` in the world after cleanup. When the indicator is
clear it writes the saved integer back into the original cell and
returns 1. On error it skips this write and returns 0 with the
exception still pending.

The [shared rule](../theories/Iris/ScalarStatus.v) works for any
scalar encoding, cell and error sentinel. Its implementation reads
only the presence of a pending exception when deciding whether to
publish. The store sees the encoded value. The [graph proofs](../theories/Iris/KeywordStatus.v)
execute both of these cases on a fresh heap.

| Path | Inner return | Indicator | Wrapper status | Final cell |
| --- | ---: | --- | ---: | ---: |
| No predicate, default -1, release writes 91 | -1 | Clear | 1 | -1 |
| Predicate writes 1, later key comparison raises | -1 | Comparison failure | 0 | 1 |

The [Caesium rule](../theories/CAPI/ScalarStatus.v) instantiates the
same program with a C integer and a pointer test on the borrowed
exception type. [Checked](../examples/parse_sparse/Checked.v) composes
both generated C bodies with the parser, release and indicator
contracts. The caller must provide permission to test the borrowed
type pointer. The wrapper acquires no reference to it.
