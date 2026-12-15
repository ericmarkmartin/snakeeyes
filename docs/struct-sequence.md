# Struct sequences

A struct sequence is a tuple subclass with a second way to address its
fields. In the [client test](../examples/struct_sequence/check_struct_sequence.py)
there are three fields. Only two contribute to the tuple length.

| Index | Named access | Tuple access | C field access |
| --- | --- | --- | --- |
| 0 | `row.first` | `row[0]` | yes |
| 1 | unnamed | `row[1]` | yes |
| 2 | `row.extra` | outside the tuple | yes |

## Class and storage

[StructSequence.v](../theories/Runtime/StructSequence.v) records the
descriptor, the visible prefix and each member in storage order. The
special pointer `PyStructSequence_UnnamedField` denotes an unnamed
position. A null field name instead terminates the C array. The model
limits unnamed fields to the visible prefix and computes the names
used for positional pattern matching. The [C binding](../theories/CAPI/StructSequence.v)
checks the layout and requires readable UTF-8 strings of suitable
lifetime. In particular CPython's member descriptors may keep pointers
to names and documentation after `PyStructSequence_NewType` returns.
Registration and allocation are runtime effects. The caller needs
current evidence of a registered class for `PyStructSequence_New`.

Instances start with a private slot for *every* field.
`PyStructSequence_GetItem` requires an in-range position and returns
a borrow, or null for an unfilled slot. It preserves the exception
indicator. `PyStructSequence_SetItem` consumes one strong reference.
Its contract requires a fresh, empty slot. The pinned release build has
no error result for a bad index and does not release an overwritten
reference. The proofs do not permit those uses.

## Ownership

[The graph proofs](../theories/Iris/StructSequence.v) track slot positions
in a separate table. The graph alone can lose hole positions while a row
is under construction. `fill_slot` changes the slot and replaces the
caller's root with an edge from the row. `freeze_row` requires every
field to be present and makes their order immutable. The resulting
object fact has exactly the tuple prefix as its `TupleItems`. The
remaining fields are strong edges too. The proof of `hidden_field`
exhibits the difference between membership in the graph and tuple
addressability. A persistent table fact alone does not prove liveness.

The [generated-client proofs](../examples/struct_sequence/Proof.v)
include `wp_install`, which transfers an owned item and then borrows it
back from the same slot. `wp_field_ref` promotes a borrowed member with
`Py_XNewRef`. The native test keeps the promoted hidden member after
releasing the row and checks the reference counts at each step.
