# Copying buffers

[BufferOrder](../theories/Runtime/BufferOrder.v) enumerates the coordinates
of a shaped buffer. `ordered_exact` and `ordered_once` prove that in either
C or Fortran order the enumeration visits every in-range coordinate once.
For a scalar the sole coordinate is the empty list. With an empty axis
there are no coordinates. `copy_coordinates` relates the number of
items to the declared byte count.

## A flat array and a view

[BufferCopy](../theories/Runtime/BufferCopy.v) separates the status of an
operation from its effect on the two byte arrays. It follows the two
distinct implementations in Objects/abstract.c and Objects/memoryobject.c
in CPython 3.13.15.

| Operation | Direct copy | Noncontiguous copy |
| --- | --- | --- |
| `PyBuffer_ToContiguous` | Requires the exact length | Requires the exact length, can reconstruct missing C strides |
| `PyBuffer_FromContiguous` | Copies the requested prefix, clipped at the view length | Clips at the view length and rounds down to whole items, requires explicit strides |

An A request preserves the physical order of an already contiguous
view. A slow A request uses C order. The allocation failure path precedes
the writes. `transfer_bound` proves the transfer length is bounded by both
the input size and the view. `transfer_exact` recovers the entire byte count
for an exact-length request on the supported domain.

The [shared contracts](../theories/Iris/BufferCopy.v) use an ordered image
of the view. The [Caesium binding](../theories/CAPI/BufferCopy.v) supplies
actual bytes, either one contiguous region or the bytes of each item
along its [address path](buffer-layout.md). This profile requires separate
ownership of the view data and the flat block. The view items are disjoint.
The binding also accounts for descriptor metadata, storage lifetime and
bounds on the implementation's intermediate address calculations.
A writable view is required for scatter.

[The round-trip client](../examples/buffer_copy/Proof.v) gathers the view
into a temporary array before scattering it back. On a gather failure
the temporary retains its original contents. If scatter fails the
temporary already holds the gathered data. The original view is unchanged
in all cases. On the packed C path `wp_packed` proves success and an exact
copy with no change to the runtime world.

## Two Python objects

[CopyData](../theories/Runtime/CopyData.v) checks both buffer slots, acquires
a writable full view of the destination and then a full view of the source.
A source acquisition failure releases just the destination. With both
acquisitions successful, cleanup runs destination first and then source,
even if the copy fails. The source view can become available only after
callbacks during destination acquisition.

With a common contiguous order, `PyObject_CopyData` copies the source
byte length. A shorter destination gives an error. On the indexed path
the source index advances before each pair of address calculations and
wraps to the origin for the last copy. `compatible_coverage` counts the
bytes. The `copied` relation identifies the bytes observed before and
after each transfer, before either release callback runs.

The indexed loop does not validate the rank, shape or item width of the
destination. The client rule requires proof of compatible shapes and
item widths, bounded products and safe address paths for that branch.
Storage and nonoverlap evidence must hold after both acquisition callbacks.
A length comparison alone cannot establish these facts.

[Native tests](../examples/buffer_copy/check_buffer_copy.py) cover all
three orders, padded and indirect rows, length errors, partial items,
scalar views, overlapping lifetimes of separate exports and cleanup
order for Python-defined providers.
