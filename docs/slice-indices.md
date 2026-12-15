# Reading and adjusting a slice

`Runtime/SliceIndices.v` uses the existing slice view and integer extraction
model. Passing an explicit `None` to `PySlice_New` has the same effect as
omitting that field. The four entry points have different rules.

| Entry | Contract |
| --- | --- |
| `PySlice_Unpack` | Convert step, start and stop in order. Allow `__index__` callbacks between writes. Saturate each integer to the signed size range, with a lower limit of `-PY_SSIZE_T_MAX` for the step. A zero step raises after writing the zero. |
| `PySlice_AdjustIndices` | Normalize two endpoints and return the count for a supplied nonnegative length. Require a nonzero step whose negative is representable. The operation needs no Python state. |
| `PySlice_GetIndicesEx` | Unpack then adjust for the length passed at entry. On failure the ABI function leaves the count slot untouched. Its header macro writes zero. |
| `PySlice_GetIndices` | Require integer objects or omitted values, add the length to negative explicit endpoints once and check the upper bounds. Retain partially written outputs when a field fails. |

The last function has an unusual error convention. An ordinary bounds failure
can return `-1` with no pending exception. In CPython 3.13.15 an overflowing
integer makes `PyLong_AsSsize_t` produce `-1` and raise. The old implementation
continues with that value and can even return `0` with an exception pending.
The contract and native observer check these channels separately.

`count_bounds` proves that the count fits between zero and the supplied
length. `valid_member` proves that every selected index lies inside the
sequence, including for a negative step. `wp_count` checks a generated C
client that reads its local stride only after successful unpacking.
`wp_count_bounds` proves agreement with the extended operation on success.
All three local slots are recovered on both paths, including when some
were never initialized.

The supplied length is a snapshot. An index callback can change a resizable
sequence. To use the resulting indices on such a sequence, obtain its current
length between unpacking and adjustment, or separately prove that its length
was preserved. The C bindings assume distinct, writable output slots and a
known slice object.
