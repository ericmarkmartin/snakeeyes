# A length callback that appends its receiver

[The native fixture](../examples/length/inspect.c) derives `AppendBox`
from list and registers [a C sequence length slot](../examples/length/length.c).
The slot calls `PyList_Append(self, self)` and returns seven on success.
The class inherits the mapping length slot from list. Consequently,
`PyObject_Size` and `PySequence_Size` append to the list, while
`PyMapping_Size` and `PyList_Size` read its current stored count.

## Callback and ownership

[AppendLength](../theories/Runtime/AppendLength.v) specializes the
[graph size rules](graph-size.md) to this method. It composes
[the list update](../theories/Runtime/GraphListEdit.v) with a constant
result. Growth can fail. A failed append leaves the old row intact
and installs the allocation error. The mapping method is available but
the dispatcher will not retry through it.

[The Iris implementation](../theories/Iris/AppendLength.v) supplies
the receiver once. Reusing the same handle for both argument positions
does not require duplicating a root. A successful append adds a strong
edge to the graph. The caller's borrowed handle is returned on either
exit. The method used for negative indexing shares the same service
as the public sequence length endpoint.

[The generated callback proof](../examples/length/AppendLength.v)
connects the Caesium body to that composition. It assumes a
`PyList_Append` binding for the aliased arguments, and a dispatcher
that forwards each call to the selected slot. The proof checks the
callback's branch and both return encodings. For a failed append,
`wp_stopped` proves that the generated caller returns a null pointer
without requiring any contract for its item getter.

## Reading after mutation

[MeasuredItem](../theories/Iris/MeasuredItem.v) composes an effectful
operation with a direct borrow in its resulting world. Only success
requires evidence of a readable row. The checked
[example](../theories/Iris/AppendLengthExample.v) starts with one
element and calls `client_item_after_len`. The new row is `[5, self]`,
so index 2 raises. The caller handles the exception and retries.
Now index 2 borrows `self`. The C proof `wp_retry` also allows the
exception release to reenter and change the row. Its postcondition
uses the row returned by that release. The specialization
`wp_retry_alias` uses a release that leaves the graph unchanged.

## Signed indices

The [signed clients](../examples/indexed/AppendLength.v) instead use
`PySequence_GetItem`, `PySequence_DelItem` and `PySequence_SetItem`.
Each negative index is adjusted once by the reported length of seven.
Even the failed item lookup keeps the side effect of measurement.

| Call | Index after adjustment | Row after the call | Result |
| --- | --- | --- | --- |
| Get at −6 | 1 | `[5, self]` | A new reference to the receiver |
| Delete at −5 | 2 | `[5, self]` | Success after removing the new occurrence |
| Get at −1 | 6 | `[5, self, self]` | Index error, then cleared |
| Set at −4 to 4 | 3 | `[5, self, self, 4]` | Success |
| Get at 3 | 3 | `[5, self, self, 4]` | A new reference to 4 |
| Get at −1 | Measurement fails | `[5, self, self, 4]` | Allocation error |

The last row uses a deliberately small four-slot allocation limit
in the graph model. The [native tests](../examples/length/check_length.py)
exercise the preceding rows on CPython and check reference counts
before and after releasing the acquired self-reference. They also
check dispatch through the length aliases. The wrapper proofs are
parametric in implementations of their API contracts. A proof that
the actual CPython dispatcher and allocator implement this profile
would be a separate result.
