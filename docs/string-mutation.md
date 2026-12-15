# String and bytearray mutation

`Runtime/StringMutation.v` describes the effects on Python objects. The Iris
contracts parameterize the caller's slot, owned references and storage under
construction. Only the Caesium binding mentions `PyObject **`, the layout of
the slot, `Py_ssize_t`, `Py_UCS4` and the integer status code.

## Appending and interning

| Operation | Effect on the caller's strong reference |
| --- | --- |
| `PyUnicode_Append` | Replace the left slot with the concatenated string. Clear it on error. An empty singleton can make the result identical to an operand. |
| `PyBytes_Concat` | Leave a null left slot alone. A null right argument clears the slot and preserves the error indicator. Otherwise concatenate the exported bytes or clear the slot on error. |
| Both `AndDel` variants | Also release the right reference on every path, including errors and a null destination value. |
| `PyUnicode_InternInPlace` | Reuse an existing canonical string when available. A subclass stays unchanged. An insertion failure can leave the original uninterned string in place. |
| `PyByteArray_Concat` | Return a new bytearray, retaining both operands. |

The two buffer operations record the data at copy time. For example,
acquiring the right buffer may change bytes in the left buffer. The native
test exercises that case with a Python `__buffer__` implementation.
`concat_bytes` recovers the expected concatenation from two known exact
bytes objects. The model supplies the effects of acquisition, copying,
release, reallocation and any finalizers.

In `examples/string_mutation`, `wp_append_copy` verifies a generated C client
that retains its right operand with `Py_NewRef` and transfers that temporary
reference to `PyUnicode_AppendAndDel`. The original right operand remains
available even when the left slot was cleared. On success the result has
the concatenated text, including embedded NULs.

## Resizing and writing

The contracts require a valid storage view of the appropriate type.
`PyByteArray_Resize` requires a nonnegative length. A size change is blocked
by an active export. Keeping the same length succeeds even with that export.
`PyUnicode_Resize` can move the object or copy a shared string. A negative
length is an error. On failure both operations retain the old contents and
object.

Growth initializes no new positions in the logical view. Each new cell starts
as `None`, distinct from an initialized `Some 0`. Until all positions are
filled or removed the binding uses a private builder resource. Its concrete
implementation must also prevent reads of uninitialized positions through
aliases. `PyUnicode_WriteChar` checks compactness, the index, writability and
the representation's character limit in that order. `finish_growth` and
`wp_write_last` show that writing the last missing character after a one-cell
growth restores a complete string and a normal owned reference. A failed
write returns the original builder. The native adapter exercises this with
a uniquely owned ASCII string and never exposes an incomplete string.
