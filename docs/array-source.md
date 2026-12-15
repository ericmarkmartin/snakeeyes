# Reusing a finite source

The [finite constructor](array-execution.md) can satisfy the generic
Iris collection contract at a known source. A source reference carries
the fact that its logical identity is `Source`. The runtime invariant
states that the currently observed output never has this identity.

`Runtime/EffectInvariant.v` gives rules for preserving a world predicate
on either exit of a call. It can also constrain the returned value, for
example a freshly created destination. `Runtime/ArrayInvariant.v` applies
these rules to the acquisition, estimate, worker and final release.
`Runtime/ArraySource.v` verifies the rules for the finite profile. The
invariant holds during ordinary append, relocation, cancellation and
consuming failures.

`Iris/ArraySource.v` derives `collect_spec` for each sequence conversion.
The source and the runtime invariant survive an exception as well as a
successful publication. The successful result owns a reference separate
from the source. This proof covers clients holding the refined receiver
predicate. Its assumptions about the finite input and allocator are
given by the profile.

## Two calls on one source

The two `ArrayReuse.v` modules run a tuple conversion, release the
completed snapshot, then run a list conversion on the same exhausted
source. The release consumes the result handle and withdraws each slot
reference from the active account. It preserves any separately retained
references. The second call returns an empty list. The proof initializes
the object pool and threads the caller's source reference through both
calls.

The fixture tracks one completed snapshot at a time. The reuse example
explicitly relinquishes it before taking the next snapshot. The proof does
not establish freshness relative to arbitrary older handles. Finalizers
are covered only to the extent specified by the profile.
