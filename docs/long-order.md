# When an index conversion releases its temporary

A signed conversion may borrow an existing integer or call `__index__`
and own a temporary reference to the answer. That temporary can be an
integer subclass with a finalizer. If conversion overflows, the finalizer
can observe whether the exception has already been installed.

The profile here is CPython 3.13.15 on LP64. Both C results fit the same
signed 64-bit range. The relevant paths in `Objects/longobject.c` differ.

| API | Out-of-range `__index__` result | Pending at release |
| --- | --- | --- |
| `PyLong_AsLong` | `PyLong_AsLongAndOverflow` sets a direction and releases the result. The outer call installs `OverflowError`. | None |
| `PyLong_AsLongLong` | `_PyLong_AsByteArray` reports the error. The outer call then releases the result. | The overflow exception |

Both calls return `-1` with the exception pending. A successful conversion
of the integer `-1` returns identical bytes with a clear indicator.
Converting an existing integer subclass skips `__index__` and acquires
no temporary. In contrast, when `__index__` returns a subclass,
`_PyNumber_Index` in `Objects/abstract.c` checks the result and issues a
deprecation warning. Turning that warning into an exception makes both
calls release the temporary with the warning pending, before any range
check.

## Reusing the integer contract

[Runtime/LongOrder.v](../theories/Runtime/LongOrder.v) gives the two
schedules a shared definition. It proves each equivalent to the matching
conversion in [IndexedInteger.v](../theories/Runtime/IndexedInteger.v).
Successful outcomes always agree. A failure can follow a failed index
call or an out-of-range answer, with the latter retaining the temporary
identity up to its release.

The `ReleaseFirst` profile is equivalent to the existing
`narrow (indexed_model m) CheckedSigned long_max` rule. Using that rule
for `ReportFirst` requires evidence about the modeled effects.
`narrow_iff` gives the exact condition for refinement at a given object
and world. Each observable failure of the second schedule must be a
possible failure of the first. For example, `commute_sufficient` lets
the caller interchange reporting and release on the reachable oversized
answers. `quiet_release` handles a release that leaves the world unchanged.
A direct integer or an index result proved in range also suffices.
`different_observation` supplies a counterexample for a world that records
the pending indicator at release.

[Iris/LongOrder.v](../theories/Iris/LongOrder.v) runs a payload read and
then either a direct range check or a validated index call. The release
contract consumes the result's owned reference on every exit and preserves
the pending exception. The original receiver loan returns independently.
The implementation proof composes the existing method lookup, validation,
warning, release and error operations. [UnaryRefinement.v](../theories/Iris/UnaryRefinement.v)
can transport an entire API contract or just one call at a known world.

[CAPI/LongOrder.v](../theories/CAPI/LongOrder.v) specializes this to the
same scalar encodings used by the other integer clients.
[The generated clients](../examples/integral/Order.v) distinguish a
successful `-1`, a failing subclass warning, overflow with a temporary,
and overflow on a direct integer. Their WP proofs assume the appropriate
runtime binding at the C call boundary.

For all eight scalar extraction clients,
[IntegerProfile.v](../theories/CAPI/IntegerProfile.v) chooses a schedule
from the API name. `extraction_spec` uses `ReportFirst` for
`AsLongLong`, `ReleaseFirst` for `AsLong`, and the existing integer
rules for the six other operations. [Profile.v](../examples/integral/Profile.v)
proves the generated wrappers against that contract. Clients can recover
the previous `narrow_post` using `wp_compatible_client`. Only
`AsLongLong` needs `covers_failures`, and only at the current receiver
and world. `wp_known_client` discharges it for an existing integer.
The earlier `narrow_spec` and `wp_narrow_client` remain valid for
abstract runtimes that supply their stated conversion effect.

## Executable example and native test

[LongObservation](../theories/Runtime/LongObservation.v) uses a fixed
object graph with an `__index__` method on the receiver class. The method
returns an integer subclass carrying a supplied mathematical integer.
[The Iris implementation](../theories/Iris/LongObservation.v) starts from
a checked closed graph, acquires and releases the temporary root, and
updates the indicator root and event history together. The proofs realize
the bindings as logical updates, including both overflow schedules. This
example reserves identities and records the release event. It makes no
claim about when storage is reclaimed.

The [native adapter](../examples/integral/inspect.c) creates an integer
subclass with a `tp_finalize` hook that reads `PyErr_Occurred` and records
whether the indicator is clear. The [test](../examples/integral/check_integral.py)
checks the hook, the Python exception seen by the caller and direct
subclass inputs. It additionally checks `PyLong_AsInt`, which shares
`PyLong_AsLongAndOverflow` on this target. The native adapter is test
code. The dedicated order proofs concern `client_as_long` and `client_as_ll`.
