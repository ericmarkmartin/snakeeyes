# Capsules and foreign storage

A [capsule](../theories/Runtime/Capsules.v) has a non-null payload
address and three optional fields for its name, context and destructor.
A stored name includes its address and its bytes. Validation compares
the bytes, including case, or accepts two null names. A null name and
an empty string differ.

## What the caller owns

The [Iris contract](../theories/Iris/Capsules.v) transfers the capsule's
storage obligations on successful construction and returns them to the
caller on failure. The [Caesium binding](../theories/CAPI/Capsules.v)
includes fractional read access to the original name buffer. The
application supplies the remaining invariant for the payload, context
and destructor. A raw address alone grants no access to its contents.

Setters exchange the resources required by the old and new contents.
They do not call the displaced destructor or free the old name.
[`wp_rename`](../examples/capsules/Proof.v) proves that a successful
rename takes in the new name and returns the old name's read permission.
An invalid edit does not require an exchange.

A deallocation proof needs a separate permission. `destroy_correct`
combines a selected destructor contract with a retirement rule. The
destructor receives the capsule and must preserve the exception indicator.
Changing the callback field during cleanup does not trigger another
callback. The native [adapter](../examples/capsules/inspect.c) exercises
that behavior.

The [tuple observer](occupied-tuple.md#an-observer-in-the-c-api) is a
concrete deallocation proof. CPython's capsule destructor invokes
generated client code while `PyTuple_SetItem` is still on the stack.
The callback reads the new occupant of the slot that owned the capsule.

## The CPython constructor

[The constructor proof](../implementations/cpython/CapsuleNew.v) follows
the null payload guard in `PyCapsule_New`. A null input takes the
`ValueError` branch before allocation. For a valid payload, allocation
can still fail. The successful path initializes the pointer, name,
context, destructor, traversal function and clear function. The last
two fields start at null, and the capsule starts off the GC list.

[`wp_capsule_reserved`](../implementations/cpython/CapsuleReserved.v)
connects that path to the GC allocator, the object-domain allocator
table and the memory-error reserve. With the pinned layout, one
80-byte allocation contains two GC words, two header words and the
six capsule fields. The proof retains the allocator ticket for that
exact block. Failure sets the pending exception from the reserve and
preserves the allocation count and breaker. Success increments the
counter and may request collection. Freeing the temporary can
[restore the counter](../implementations/cpython/TransientGC.v)
while leaving a collection request pending.

The [setter proof](../implementations/cpython/CapsuleWrite.v) handles
valid calls to `PyCapsule_SetName`, `PyCapsule_SetContext` and
`PyCapsule_SetDestructor`. It requires permission to write the field
and preserves the payload and the supplied raw address. Lifetimes
of the pointees remain the client's responsibility.

## Validation and import

The [find client](../examples/capsules/capsules.c) checks validity before
getting the pointer. Since no callback can intervene, `wp_find` shows
that a match returns the payload address and a mismatch returns a null
pointer without setting an exception. Calling the pointer getter directly
with a mismatched name raises an error.

`PyCapsule_Import` imports the first component of a dotted name and uses
attribute lookup for the rest. The rule includes releasing intermediate
references and comparing the final capsule's name against the complete
path. The caller needs separate evidence that the payload outlives the
release of the final reference. The legacy `no_block` flag is ignored.
The [tests](../examples/capsules/check_capsules.py) include an attribute
callback that changes the payload before the final comparison.
