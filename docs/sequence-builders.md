# Building a list or tuple

[BuilderExample](../theories/Iris/BuilderExample.v) proves `build_and_promote`
for both families from an empty interpreter. It allocates the classes, item
and error reserve, creates a one-element sequence, initializes the slot and
retains the selected item. The caller gets the original item root, a second
independent root from the read, and the new sequence root.

## Construction rules

[BuilderProfile](../theories/Runtime/BuilderProfile.v) selects a capacity for
each family and fresh identities outside the entire graph domain, including
tombstones. It distinguishes negative sizes from requests over capacity.
This implementation reserves its exception instances and defers collection
on release. The generic contracts allow other policies.

| Step | Proof | Resource change |
| --- | --- | --- |
| Create | [builder_create](../theories/Iris/BuilderNew.v) | Allocate a private builder with vacant slots or raise an exception. |
| Retain an input | [builder_retain](../theories/Iris/BuilderNew.v) | Preserve the loan and acquire an independent root. |
| Store | [builder_fill_spec](../theories/Iris/BuilderFill.v) | Transfer the incoming root into an edge, then release the displaced item if any. |
| Refuse | [builder_shared_spec](../theories/Iris/BuilderFill.v) | Consume the incoming root before installing the exception. |
| Expose contents | [builder_publish](../theories/Iris/BuilderState.v) | Trade the complete builder for a handle and a view of its initialized contents. |
| Read | [builder_read_spec](../theories/Iris/BuilderArray.v) | Promote an item to a new root or install the index error. |

On an invalid index the private builder is returned unchanged. The shared
tuple rule applies to tuples explicitly in the `Published` phase. The
client-side publication rule exposes an initialized view without changing
the world. A runtime changing the phase itself can use
[SequenceStorage.publish_builder](../theories/Iris/SequenceStorage.v).
Tuple reads use the same logical entry as the
[tuple implementation](tuple-implementation.md). Lists read the payload
table. Both families use the same promotion proof.

[BuilderSingleton](../theories/Iris/BuilderSingleton.v) discharges all four
premises of the generic singleton construction rule. The stronger
`run_builder_one_fresh` identifies the new object when the capacity permits.
The logical bindings have realization proofs yielding result witnesses and
postconditions by Iris updates.

## C clients

The [Caesium proofs](../examples/construction/Builder.v) expose the world
between installation and release, or between release and error creation on
rejection. They allow those steps to execute callbacks. The singleton proof
uses the storage model to recover the graph of the new tuple or an allocation
error. The C entry point contracts remain assumptions.

[Native checks](../examples/construction/check_construction.py) exercise
same-object replacement, both signed index extremes, and a shared empty
tuple. The helper keeps incomplete sequences inside C.
