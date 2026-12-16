# Bytes concatenation

The `bytesconcat` generator extracts `bytes_concat`, `PyBytes_Concat`
and `Py_TYPE` from CPython 3.13.15's preprocessed `Objects/bytesobject.c`.
It checks the function types against that unit and the projected
declarations. The `Py_buffer` fields and `tp_name` offsets use the
same pinned x86-64 layout checks as
[bytearray concatenation](cpython-bytearray-concat.md).

The three `Py_CLEAR` expansions and one `Py_SETREF` expansion declare
eight temporary variables. The generator makes `__typeof__(*pv)`
explicit as `PyObject *` and gives the three pairs of block-local
`Py_CLEAR` names distinct suffixes for RefinedC. It checks the exact
source and compares compiled native code before and after those
changes. Both error sites use a checked four-pointer adapter for
`PyErr_Format` and an external format literal. Calling that adapter
requires a separate contract for formatting and setting the exception.
The proof concerns the generated Caesium evaluation order. The native
comparison provides a regression check on this target.

## The caller's slot

`BytesConcatFrame` records separately the address of the caller's
slot, the object stored in it and the temporaries for each update.
`BytesConcatTemps` proves the indirect save and replacement steps.
`BytesConcatClear.wps_bc_clear` checks all three expansions, including
the path where a failing resize has already set the pointer to NULL.
When the saved object is present, the cleared slot is available to the
release continuation before `Py_DECREF` runs.

`BytesConcatNull.wp_client_concat_missing` and
`wp_client_concat_del_missing` link the two generated C clients when
either operand is absent. If the slot starts empty, `PyBytes_Concat`
does nothing. If only the right operand is NULL, it clears the slot
and releases the old reference. [The consuming wrapper](cpython-append.md)
also calls `Py_XDECREF` on the right operand, including when both
arguments are absent. These proofs preserve a pre-existing exception
and use `Runtime.StringMutation.append` for the precise order of
effects. They require physical count access and a continuation for a
last-reference deallocation. They call the extracted decrement and
checked immortal-bit bodies without any buffer or allocator assumption.
