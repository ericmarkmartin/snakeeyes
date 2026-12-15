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

## Release and finalization

`Py_DECREF` reads the full eight-byte `ob_refcnt`.
[CountWord.v](../implementations/cpython/CountWord.v) proves that
the increment proof's low word and an exclusively owned zero upper word
encode this signed value in the aligned object header. It also proves
the reverse split after a store and handles fractional access at
saturation. [ReleaseCounts.v](../implementations/cpython/ReleaseCounts.v)
adds the upper words to `counted_runtime` to form `release_runtime`.

The generator checks the exact pre-decrement expression in the pinned
source. RefinedC needs it split into a subtraction, a store and a test
of the stored value. This keeps one read and one write to the original
field. The generator compares optimized assembly before and after this
change.

The original `_Py_IsImmortal` narrows the value to signed 32 bits.
Caesium has no step for that cast above 2³¹ − 1, as
[Immortal.v](../implementations/cpython/Immortal.v) proves.
`wp_shared_decref` uses the translated signed check for a shared mortal
count and needs no deallocator. The general proof uses a separately
named unsigned sign-bit check. `sign_bit_spec` proves agreement with the
target's arithmetic interpretation of signed narrowing on every unsigned
32-bit count. The generator also compares optimized assembly for the
two implementations, including a standalone guard. These compiler checks
apply to this build and provide no formal compiler-correctness guarantee.

`wp_counted_release` proves `decref_spec` for that specialization.
A null argument leaves the runtime unchanged. A non-null argument
consumes exactly one logical root. Immortals keep the same physical
count. Shared mortal counts decrease by one. On the last mortal root the
proof derives that the graph has no edge to the object and its outside
count is zero. It hands the zeroed header, other counts, updated root
store and remaining runtime state to `deallocate_last`. With the full
object fact, `retire_last` also justifies retiring the identity in the
ghost store. A concrete `_Py_Dealloc` proof still needs to account for
callbacks, changes to outgoing edges, resurrection or retirement, and
restore the runtime with the original exception indicator.

## What the implementation must supply

`counted_runtime` requires an existing object store and the matching
physical count cells. The caller supplies a fixed object address map,
the separate `outside` counts and a resource `rest h err` for the remaining
heap and pending exception. The increment proofs preserve all three.
They do not initialize these resources from a running interpreter, check
the accuracy of external counts, or maintain them across graph mutations.

[ReferenceClients.v](../implementations/cpython/ReferenceClients.v) connects
the generated dictionary and iteration clients to the exported
`Py_NewRef` and `Py_IncRef` functions and their actual inline callees.
Its tuple client links the `Py_XNewRef` promotion after `PyTuple_GetItem`,
including the null return with a pending exception. Its strong list client
uses the generated `valid_index` on nonnegative indices and the generated
`_Py_NewRef` on a hit. Both indexed proofs still require the
[array layout and error dependencies](cpython.md) for the selected object
family.

[ReleaseClients.v](../implementations/cpython/ReleaseClients.v) connects
the generated iteration client to `Py_DecRef` and its callees. It still
takes contracts for fetching the next item, examining the exception
indicator and deallocating the last mortal reference.

[PromoteClients.v](../implementations/cpython/PromoteClients.v) connects
`PyObject_SelfIter` and `PyObject_Type` to the generated promotion path.
For `PyObject_Type`, [Headers.v](../implementations/cpython/Headers.v)
adds the physical `ob_type` fields to the count representation. A class
projection identifies each such link with the logical class of its
receiver. The header access proves the nonnull case, so the client does
not require a contract for the null-input error path.

## Identity and constant returns

[CountedIdentity.v](../implementations/cpython/CountedIdentity.v) reuses
the release headers for `Py_Is`. The exclusive upper word rules out two
distinct live objects at the same address. Even a fractional low word
suffices to show that an allocation is still alive.

[ConstantCounts.v](../implementations/cpython/ConstantCounts.v) models one
initialized interpreter. Each permitted world projects to a heap where
all ten constants are live. Their addresses remain fixed. Alongside the
release headers, `initialized_table` supplies the ten table entries and a
fractional share of each constant's saturated low word. This is a stronger
hypothesis than the runtime's high-bit immortality test. The two shares
must agree, so the retain update can issue a new root without writing
memory. The borrowed interpretation of the same getter issues no root.

[ConstantClients.v](../implementations/cpython/ConstantClients.v) links
the generated getter, borrow and promotion clients. Invalid IDs require
a contract for `_PyErr_BadInternalCall` with the exact source filename
and line number. For valid IDs, `wp_counted_constant_true` follows
`Py_GetConstantBorrowed`, `Py_GetConstant`, `Py_IsTrue` and `Py_Is`
without any error-helper contract. The table and the count shares are
preconditions. These proofs start after `_Py_GetConstant_Init`.
