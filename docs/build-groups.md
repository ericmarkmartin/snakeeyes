# Constructing a group of Python values

A [job](../theories/Iris/BuildJob.v) represents the work needed for one
value in a format. It has a runtime relation, a binding and a description
of the resources that come back to the caller. Preparing it can consume
a linear resource. For example, an `N` job takes one strong reference.
A successful job supplies exactly one such reference to its consumer.
The consumer can be the caller, a container or the cleanup code.

A prepared job must work in the world where it actually runs. An earlier
callback can have mutated that world or raised an exception. The
`callback` rule therefore takes a proof for each possible starting world.
The caller can use an invariant to restrict those worlds.

## List and tuple construction

The [sequence worker](../theories/Runtime/BuildGroup.v) requests storage
for the full number of units, processes the units from left to right and
stores each successful result. Its [Iris proof](../theories/Iris/BuildGroup.v)
indexes the private storage by the number of unfilled positions.
Allocation supplies the initial index. Each store transfers one owned
result and reduces the index by one. The publication rule needs index
zero. The theorem `prepare_group` gives the group the same contract as a
single job. It can therefore be used inside another group.

The theorem `success` describes the whole path through allocation, each
conversion, storage and delivery in both directions. The corresponding
`failure` theorem distinguishes allocation failure from one failed
conversion after a successful prefix. In the latter case the worker
processes all remaining units **before** abandoning the partial container.

[Storage laws](../theories/Runtime/BuildPayload.v) relate a private prefix
to the published contents. The `known` theorem specializes them to jobs
with known successful results. The `unwind` theorem exposes the reverse
release order for private containers destroyed immediately.

[One implementation](../theories/Runtime/BuildSequence.v) keeps the
prefix private until a batch install. It assumes no escape of partially
initialized storage. Completed lists use the existing construction
model. The tuple path also includes the empty singleton and publication
step. Theorems `tuple_equiv` and `automatic_equiv` recover the original
[object contract](build-value.md) for any number of `N` units, on success
and on failure.

## Processing unused arguments

CPython's [cleanup loop](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L106-L130)
still runs converters. Simply releasing the remaining transferred
references would miss their effects.

1. Attempt to obtain scratch space, even for an empty suffix. A failure
   here can replace the original error.
2. Take the pending exception and run the next job with a clear
   indicator. Restore the saved exception. If the job raised, installing
   the saved error [releases the secondary error](https://github.com/python/cpython/blob/v3.13.15/Python/errors.c#L25-L30).
   This step can run code.
3. Keep successful results in scratch space when available. Otherwise
   release each one immediately. Continue with the next job.
4. Release any held successes in reverse order. Failed jobs left holes.

The [runtime relation](../theories/Runtime/BuildDrain.v) permits each
release to change the world. Its [Iris implementation](../theories/Iris/BuildDrain.v)
keeps the saved exception rooted during each job. The theorem
`run_discard` returns the resources promised by every job alongside the
resulting pending exception. The storage and exception primitives remain
obligations for a runtime implementation. The scratch model describes
the choice of release order and assumes immediate destruction of the
private scratch tuple.

## Dictionaries

[Dictionary construction](../theories/Runtime/BuildMap.v) pairs the
direct children of a dictionary. A converter uses two C arguments but
supplies one child. An odd child count raises a diagnostic and still
runs cleanup on every child. After a successful allocation, each pair
is converted key first, value second. Assignment can invoke hashing or
equality and may change the world on either exit. On success, the
worker drops its temporary references to the key and then the value
before moving to the next pair.

If assignment fails the worker processes all later pairs first, then
drops the key, the value and the dictionary in that order. A key
conversion failure includes the paired value in the unused suffix.
The [Iris worker](../theories/Iris/BuildMap.v) keeps a separate root for
every live temporary through assignment, including when key and value
alias. It returns the original dictionary identity on success. Its
contents depend on the actual assignment and release effects.

The [sequence](../theories/Iris/RealizeBuild.v) and
[dictionary](../theories/Iris/RealizeMap.v) proofs also compose total
logical implementations of the primitive services and jobs. A
language binding with a partial-correctness WP can use the ordinary
rules without a termination claim.

## Nested formats and generated C clients

[BuildPlan](../theories/Runtime/BuildPlan.v) separates the order of
individual arguments from the number of children in each group. Its
top-level rule produces Python `None` for no children, returns a single
child directly and packs several children in a tuple. A nested empty
group counts as one child. The [unit interpretation](../theories/Runtime/BuildUnits.v)
reuses the object, integer, character and string operations.

The [Iris compiler](../theories/Iris/BuildPlan.v) composes the proofs
for arbitrarily nested groups. Its `semantics` theorem relates the
compiled operation to the runtime evaluator. The theorem `resources`
recovers the output resources of every leaf in argument order.
`run_plan` includes publication of the final handle. The primitive
storage and callback proofs are explicit inputs.

The [C binding](../theories/CAPI/BuildPlan.v) uses the canonical format
without separators. It requires a format length within the signed
32-bit bound to keep the grouping depth and child counts representable.
Each borrowed pointer in this profile requires its own loan. The
flat object contract also supports a single shared loan for aliases.
A converter needs a proof that its result is a new reference on success
or null with a pending error on failure. The caller supplies any resources
the converter consumes.

The [C clients](../examples/build_groups/build_groups.c) have direct
signatures for two objects, an object plus a promoted integer and a
counted string, and four converters. The `va_list` client reads a copy.
[The pair proof](../examples/build_groups/Pair.v) specializes `[NN]`
to two transferred roots, possibly at the same address. A successful
list contains both occurrences. An allocation failure consumes them
through the existing disposal relation.

The [native tests](../examples/build_groups/check_build_groups.py)
also check a dictionary containing a list with an integer and counted
UTF-8 text. A [callback observer](../examples/build_groups/inspect.c)
records calls and capsule destruction. For `[O&(O&O&)O&]`, if callback
3 raises, the inner tuple drops result 2 before callback 4 runs. After
callback 4, cleanup drops result 4 and finally result 1. Tests also
exercise a secondary exception, an odd dictionary and a failing hash.

## Linking a builder

[The link theorem](../theories/Iris/BuildLink.v) combines a format
reader, a proof for each kind of leaf, the group services and the
returned handle protocol. A structural erasure lemma makes the worker
independent of the logical input descriptions. In the
[C specialization](../theories/CAPI/BuildLink.v), the worker receives
each format token and its typed arguments. The callback's promised
effect, the identity of an object and the contents of a string appear
only in the proofs.

The theorems `direct_entry` and `cursor_entry` recover the same
contracts used in the client proofs. An implementation still has to
prove that the reader decodes the concrete arguments, that each
service has its stated effect and that the implementation's execution
realizes the composed program. These theorems do not assume that
CPython's builder body has been verified.

The [dispatch proof](../theories/CAPI/BuildDispatch.v) uses the physical
token to choose the operation. `O` and `S` obtain a new reference,
`N` consumes one and all three ampersand forms call the supplied function.
A [held reference](../theories/Iris/Adoption.v) hides the binding's handle
while retaining its ownership. Importing a failed call requires both an
absent handle and evidence of the pending exception. Publication hands
out the very same reference, without another retain. The theorem
`assemble` leaves the container services, singletons, null error and
integer and string constructors as separate premises.

## Recovering the tree from arguments

For the canonical grammar, the [decoder](../theories/Runtime/BuildRead.v)
consumes typed arguments from the front while matching closing delimiters
with their openers. A second byte `#` or `&` consumes a second argument.
The theorem `decode_plan` recovers the erased tree for every well-formed
input. This is a round trip on the supported grammar. The decoder alone
does not validate unknown format bytes or argument types.

[The C reader](../theories/CAPI/BuildReader.v) proves
`dispatch_determined`. For the same format bytes, fixed import and
argument values, two different logical descriptions must produce the
same dispatch tree. The theorem `direct_api` uses the argument values
and the theorem `cursor_api` uses a loan on an active typed cursor.
Both return the format and the argument source to the caller.
The reader proves the decoding step over those loans. Reading a real
variadic call frame still requires an implementation of the ABI projection.

## Predicting a failed group's trace

[The trace calculation](../theories/Runtime/BuildTrace.v) predicts the
first error and the observed order of calls, releases and replacement
of later errors. The theorem `predict` assumes that container and
scratch allocations succeed silently, and specifies which events each
child and release records. Other parts of the world may change.
The prediction is conditional on these observations. It does not
restrict the allocation failures permitted by the general contract.

[The C proof](../examples/build_groups/Callbacks.v) applies the calculation
twice for `[O&(O&O&)O&]`. Positive numbers are calls, negative numbers
are capsule destructions. The proof assumes that the errors themselves
have external owners and displacing one has no visible effect.

| Failing calls | Exception returned | Predicted events |
| --- | --- | --- |
| 2 | Error from 2 | `1 2 3 -3 4 -4 -1` |
| 3 | Error from 3 | `1 2 3 -2 4 -4 -1` |
| 2 and 3 | Error from 2 | `1 2 3 4 -4 -1` |

`wp_trace` gives a null result, the exact pending exception, the final
log and the resources returned by all four converters. The native
observer checks these same three traces against the pinned interpreter.
