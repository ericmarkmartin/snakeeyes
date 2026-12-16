# PyNumber_Long and callback order

The effective numeric slots of a non-null argument determine the first
three paths through CPython 3.13.15's `Objects/abstract.c:PyNumber_Long`.
A Python override can run even when the object already contains an
integer payload.

| Observation on entry | Operation | On success |
| --- | --- | --- |
| Exact integer | Retain | A second reference to the argument |
| Otherwise, `nb_int` present | Invoke and validate `__int__` | Transfer an exact result or copy a strict subclass |
| Otherwise, `nb_index` present | [PyNumber_Index](indexed-result.md) | Transfer or copy as for ordinary indexing |
| Otherwise | Bind `__trunc__` | Warn, call, release the callable, then classify its result |
| No `__trunc__` | Convert string or buffer input | Depends on the parser and its helpers |

A failing selected slot, descriptor getter or warning terminates the
conversion. In particular a descriptor raising `AttributeError` is
different from a method missing from the class. The native regression
uses a string subclass whose contents would otherwise parse successfully.

## Sharing validation and ownership

`Runtime/IntegralMethods.v` applies the same validation algorithm to
`__int__` results that the indexing protocol applies to `__index__`
results. It supplies the appropriate diagnostics and warning handler.
An invalid result is released with the type error already pending.
A strict integer subclass remains live during the warning. If that
warning raises, the new error is pending when the subclass is released.
Otherwise the payload and strict-subclass status survive and the
normalizer constructs an exact copy before releasing the subclass.
`subclass_int` gives both paths as an equivalence.

`Iris/Consumption.v` distinguishes an operation borrowing its argument
from one consuming a temporary on both exits. It proves how to compose
the two, how to chain two consumers and how to implement a consumer
using a borrowed call followed by a release. `Iris/IntegralMethods.v`
uses these rules with the existing indexing, warning and copy services.
A result may reuse the receiver's identity. It still owns a separate
reference.

## Reentrancy during truncation

`Runtime/BindTarget.v` disables the direct-call plan for
`_PyObject_LookupSpecial`. It is also used by the rendering contracts.
`Runtime/TruncMethod.v` keeps the object returned by the descriptor
through the delegation warning. `validate_after_drop` locates the
integer check in the world **after the captured callable is released**.
An integer subclass returned by `__trunc__` is copied without a second
warning. A non-integer implementing the index protocol is converted by
`PyNumber_Index` and then released with its result or error protected.

`Iris/TruncMethod.v` derives the fallback binding from lookup and getter
services, warning, target call, release, result validation and parsing.
Its realization theorem applies when each service can be run to a
result by an Iris update. The ordinary specification also works with
language bindings providing partial correctness.

In `examples/conversion/check_conversion.py`, the warning handler
replaces `__trunc__` with a function returning 72. The current call
still invokes the previous callable. Its destructor installs
`__index__` on the provisional result, making the conversion return 91.
A second call returns 72. The tests also exercise warnings promoted to
errors, descriptor failure, the differing behavior of integer subclasses
under indexing and integer conversion, and embedded zeros.

## Scope of the exact-integer guarantee

`Runtime/NumberLong.v` proves `exact_or_parsed`. With accurate exact-type
flags, payload observations and stability of an independent result
across cleanup, a successful call returns an exact integer or went
through the input parser after missing every numeric method.
`exact_when_parsed` reduces the remaining obligation to successful
parses of the particular input in the particular starting world.

For large decimals, `Objects/longobject.c` can delegate to
`_pylong.int_from_string` above 6000 decimal digits in the pinned
build. With the digit limit disabled the test replaces that helper
with one returning a large positive strict integer subclass. The
same object comes back through `str`, `bytes`, `bytearray` and
`memoryview` paths with one extra root. A `finally` block restores
the function and digit limit. The result is deliberately too large
for small-integer canonicalization.

`Iris/NumberLong.v` publishes the result of a language-independent
binding. `CAPI/NumberLong.v` proves equivalence with the Caesium WP
including the receiver, owned result or null, and exception indicator.
`long_refines` recovers the older `AsLong` contract under route coverage,
visibility of exact results and exactness of the fallback. A single
call can instead use `wp_long_as` with evidence just for that argument
and world. `inexact_not_projected` explains why a native parser returning
a subclass cannot have the old guarantee if the exact-type flag is
faithful.

`examples/conversion/NumberLong.v` proves the generated C
`client_long` using the new contract, including `wp_trunc_client` for
a known descriptor trace and `wp_long_exact_or_parsed` for unknown
inputs. These theorems assume a conforming API binding. Native tests
check selected traces of the pinned interpreter independently.


## A changing graph with a runnable binding

`Runtime/TruncGraph.v` gives a finite object graph with two mutable
class entries. The receiver and provisional result each carry a decoy
instance entry. Implicit method lookup inspects the class instead.
`Runtime/TruncCapture.v` computes the first conversion in six modes.

| Mode | Last completed action | Visible outcome |
| --- | --- | --- |
| Normal | Release the provisional result | Integer 91 |
| Getter fails | Attempt to bind | Getter exception |
| Delegation warning raises | Release the captured callable | Warning exception |
| Callable raises | Release the captured callable | Body exception |
| No index installed | Release the invalid temporary | Type error |
| New index method raises | Release the provisional result | Index exception |

The warning replaces the class entry before invocation on the normal
path. Releasing the captured callable then installs the index method on
the result class. `installed_late` proves the slot is missing when the
call finishes and present after release. `captured_then_replaced`
proves that the first conversion returns 91 while a second lookup on
the same receiver returns 72.

`Runtime/GraphEdit.v` tracks edits that preserve all incoming roots.
`Iris/GraphEdit.v` realizes them using the authoritative heap, its
record fragments, a multiset of roots and a separate world and
indicator token. Each edit checks new roots in the resulting heap.
`Iris/GraphAnswer.v` gives one rule for issuing either a successful
result or a pending exception. The graph fixture reserves identities
and models callbacks during release. It does not assume every decrement
immediately destroys its referent. The native failure tests use static
methods to keep the provisional object and callable out of traceback
frames so the last references can disappear during the conversion.

`Iris/TruncServices.v` and `Iris/TruncCapture.v` implement the checked
dispatch from graph-backed services. The index worker uses the proven
single-call effect of the selected method. The truncation worker
performs the lookup, getter, callback and two releases separately.
`Iris/PublishedExecution.v` recovers the caller's resources and any
published reference when running such a binding. The same rule is used
by the [index and formatting example](indexed-result.md).

`Iris/TruncRuns.v` bootstraps the graph, proves all six outcomes and
runs two conversions while retaining both successful results. Its
`reuse_first` proof also reconverts the first result, establishing a
multiplicity of at least two for that identity. The corresponding
Caesium proofs in `examples/conversion/TruncCapture.v` use the generated
`client_long` against the same pure actions. The graph implementation
and the C client use different handle representations. Linking them
would additionally require a representation theorem.


## One retry after clearing an exception

The generated `client_long_retry` returns a successful result unchanged.
On the first failure it calls `PyErr_Clear` and tries `PyNumber_Long`
once more. `examples/conversion/Proof.v:wp_long_retry` verifies the body
with the shared retry rule for object-returning C calls. It reopens the
receiver loan in the world after clearing the exception. A second
failure escapes with its indicator intact. The caller supplies evidence
that an owned handle can be tested against null.

`Iris/RetryCall.v` proves the language-independent counterpart for
borrowed inputs. Both proofs use `Runtime/RetryOnce.v`. The relation
records effects of both the failed attempt and the release of its
exception. `Runtime/TruncRetry.v` specializes it to the six conversion
modes. If a getter fails before the warning can replace the method,
repeating the call can give the same error. If releasing the exception
installs the new method, the retry returns 72. A failure *after* the
warning can recover even when clearing leaves the dictionary unchanged.

`Iris/TruncRetry.v` composes the graph services with the indicator
contract and realizes both outcomes from a fresh graph.
`examples/conversion/TruncRetry.v` proves the same behaviors at the
generated C call. The native tests use an exception with a finalizer
that optionally replaces `__trunc__`. They also check a second
promoted warning, recovery from body or index failures, and reference
counts when the first attempt succeeds.
