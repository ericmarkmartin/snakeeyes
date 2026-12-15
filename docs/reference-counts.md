# Connecting CPython counts to Iris roots

[ReferenceCounts.v](../implementations/cpython/ReferenceCounts.v) gives
one CPython representation of [logical ownership](../theories/Iris/Ownership.v).
It covers the GIL build of CPython 3.13.15 on the pinned little-endian
target. The public Iris contracts make no choice of reference count width.

For each live object `x`, the representation tracks three sources of
strong references.

* `graph_incoming h` counts each class link, base, attribute value, tuple
  element and extra edge in the live object records. A tuple containing
  `x` twice contributes two references. `graph_incoming_spec` relates
  membership in this multiset to `strong_edge`.
* `outside h x` accounts for references held elsewhere by the runtime.
  Together these two components form `external_count h x`.
* The multiplicity of `x` in the authoritative root multiset counts
  references issued to clients. The client owns one `root γ x` per
  such reference.

For a positive low word below 2³¹, `count_matches` requires exact equality
with the sum. In the high-bit range CPython treats the object as immortal.
Here the low word must be at least the sum capped at 2³² − 1. Removing
a root can leave the word unchanged, as proved by `immortal_sticky`.
At 2³² − 1 every further increment skips the store. This boundary permits
additional logical roots even when the physical word has saturated.

[Increment.v](../implementations/cpython/Increment.v) proves the memory
update, including the unsigned carry. The representation lends the low
word exclusively for a write or fractionally at saturation. After this
step, `retain_live` applies `root_acquire` and restores the object store
and every count. `counted_arguments` uses the receiver's object fact to
establish liveness. `counted_borrows` instead uses the current heap's
liveness predicate.

## What the implementation must supply

`counted_runtime` requires an existing object store and the matching
physical count cells. The caller supplies a fixed object address map,
the separate `outside` counts and a resource `rest h err` for the remaining
heap and pending exception. The increment proofs preserve all three.
They do not initialize these resources from a running interpreter, check
the accuracy of external counts, or maintain them across graph mutations.
The proofs cover increment and promotion. Release, finalization and
retirement need their own correspondence with the concrete runtime.

[ReferenceClients.v](../implementations/cpython/ReferenceClients.v) connects
the generated dictionary and iteration clients to the exported
`Py_NewRef` and `Py_IncRef` functions and their actual inline callees.
Its tuple client links the `Py_XNewRef` promotion after `PyTuple_GetItem`,
including the null return with a pending exception. Its strong list client
uses the generated `valid_index` on nonnegative indices and the generated
`_Py_NewRef` on a hit. Both indexed proofs still require the
[array layout and error dependencies](cpython.md) for the selected object
family.
