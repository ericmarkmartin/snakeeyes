# Buffer requests and release

[BufferAccess](../theories/Runtime/BufferAccess.v) describes requests for
writable storage, format strings, shapes, strides, contiguity and indirect
addressing. It uses the [geometry and address rules](buffer-layout.md).
The profile covers conforming slots and a valid, non-null descriptor.
The access modes `PyBUF_READ` and `PyBUF_WRITE` are rejected as complete
request words. A full request can legitimately include the same bit
as `PyBUF_READ`.

`PyBuffer_FillInfo` describes a one-dimensional byte array, with optional
format B, inline length and unit stride. It can attach a new reference
to an exporter or describe raw storage with a null owner. The caller
keeps responsibility for the underlying memory. Initializing the fields
alone cannot account for an exporter's internal registration.

`PyObject_GetBuffer` selects the receiver's slot. Its callback can return
a view owned by a different object. In particular a Python-defined
`__buffer__` can cause CPython to make a wrapper holding the provider and
the returned memoryview. The [shared Iris contracts](../theories/Iris/BufferAccess.v)
give the client a descriptor and an independent [export ticket](buffer-exports.md)
for its actual owner on success. A simple request guarantees a C-contiguous
view. Its length counts bytes even if the original item size is larger.

`PyBuffer_Release` consumes the active descriptor and ticket. The optional
release hook on the current owner runs while the reference is still held.
CPython then clears the owner field and drops the reference. The hook and
the last-reference finalizer can each change the world. The contract
assumes proper preservation of the pending exception. An export grants
no permission to release the same view twice.

## Using a view in C

The [Caesium binding](../theories/CAPI/BufferAccess.v) exposes the base,
owner, length, item size, writability and rank. The exporter supplies a
resource for the remaining fields, shared metadata and private release
obligations. Actual reads and writes require separate byte permissions.

[The client](../examples/buffer_access/Proof.v) saves the length while
the view is active, releases it and returns the saved value. On failure
it propagates the exception without inspecting the output. `wp_known_size`
pins down the exact result from evidence about the exporter at acquisition,
even if its contents change during release. `wp_stack_size` allocates the
descriptor in the C stack frame and recovers the whole frame on both exits.

[Native tests](../examples/buffer_access/check_buffer_access.py) check
aliasing, resize refusal while a second export is live, a reversed view,
a Python release hook that changes the data, and the provider's lifetime.
They also check an implementation detail relevant to error recovery.
On CPython 3.13.15, `PyBuffer_FillInfo` can reject a read-only buffer
without writing `view->obj`, despite the statement in Doc/c-api/buffer.rst
that it sets that field to null on error. Early failures in
`PyObject_GetBuffer` can also leave it unchanged. A failed operation
returns the writable descriptor storage with its contents unspecified.
