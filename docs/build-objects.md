# Building object references on the graph

This profile implements the [flat object formats](build-value.md#object-arguments)
of `Py_BuildValue` and `Py_VaBuildValue`. The ordinary path takes live pointers. A single ungrouped null input
has a separate path.
The [decoder](../theories/Runtime/BuildTags.v) reads the actual format bytes
and recovers both the grouping and the ownership of each argument.
`parse_exact` proves that decoding succeeds precisely for the supported
spellings. Spaces, tabs, commas and colons are allowed, and `S` acts like `O`.
Nested groups, converters and non-object units have separate contracts.

## Sharing a pointer

Consider a call with the same object in both positions. The types of the
format units determine how many independent strong references the client
needs. The [generated pair proof](../examples/build_value/Graph.v)
`wp_alias_pair` covers all four combinations.

| Units | Caller roots supplied | Caller roots kept on either exit |
| --- | ---: | ---: |
| `OO` | 1 | 1 |
| `ON` or `NO` | 2 | 1 |
| `NN` | 2 | 0 |

On success the caller also owns one root for the resulting tuple.
Each tuple slot holds an edge to the input object.

The [input proof](../theories/Iris/ObjectInput.v) permits the caller to
reuse a loan across retained positions. Every transfer opens an independent
loan whose closing step hands the root to the builder. This handles
repeated arguments even when every position passes the same address. The [Iris worker](../theories/Iris/ObjectBuild.v) also
handles lone units. An ungrouped `N` moves the root directly to the
result. An ungrouped `O` or `S` acquires a new root. An empty format
acquires a root to the reserved Python `None`, while `()` uses the
cached empty tuple.

## Allocation and recovery

The [policy](../theories/Runtime/ObjectBuild.v) reuses the
[tuple builder](tuple-pack.md) with a fixed maximum payload length. On
publication the tuple already holds every edge when the builder surrenders
the transferred roots. An oversized request fails before publication.
The attempted disposal tuple has the same length and also exceeds the
limit. The service then drops each transferred reference in argument
order, keeping the reserved allocation error pending. This profile defers
collection. Other allocation policies and effects of finalizers remain
available in the [general contract](build-value.md#allocation-failure).

[One execution](../examples/build_value/Execution.v) starts from a
freshly allocated graph and a two-slot limit. It uses a lone `S` to
acquire a second reference to a list. The format `(S:N)` then borrows
one reference and consumes the other, publishing a tuple. The final
`NONN` call exceeds the limit and consumes the tuple and two independently
owned references to Python `None`. The caller still has its original list
root and an allocation error is pending.

## A null pointer and Python `None`

The [combined entry](../theories/Iris/BuildNullable.v) selects the
exception path for a lone null input to an ungrouped `O`, `S` or `N`.
A live handle to Python `None` goes through the ordinary object worker.
The [C proof](../theories/CAPI/BuildNull.v) derives both contracts from
a single entry link.

On the null path, [the worker](../theories/Iris/BuildNull.v) reads the
pending exception slot. A saved exception is left untouched. If the
slot is clear, the worker acquires a root for the reserved system error
and installs it. This is a policy for error identity. The
[general relation](../theories/Runtime/BuildValue.v) also permits a
runtime that allocates a fresh error instance.

[The client proof](../examples/build_value/Nullable.v) contrasts
`wp_none` with `wp_null` and reuses one variadic cursor in `wp_twice`.
The second call observes the error left pending by the first. A
[native observer](../examples/build_value/inspect.c) runs this sequence
for each supported unit with a clear indicator and with a saved
exception. It checks the second null result, and the native tests
confirm that a supplied exception is still the same object.

## C boundary

The [entry link](../theories/CAPI/BuildWords.v) requires each foreign
body to read the format and direct arguments or a copy of the variadic
cursor. [Live object words](../theories/CAPI/CheckedHandle.v) must belong to the
pointer table. A null or unknown pointer cannot be treated as an input
object merely because the mathematical decoder has a default value.
The link restores the original format bytes and cursor resources on
either exit. [The bridge](../theories/CAPI/ObjectBuild.v) uses the
[logical service](../theories/Iris/BuildTags.v) to derive the existing
client specifications from that link. The implementation of those C
bodies remains a separate proof obligation.

[Native checks](../examples/build_value/check_build_value.py) exercise
mixed and repeated transfers, check the reference counts when a caller
uses a copied cursor twice, and follow an aliased input until the last
tuple is released.
