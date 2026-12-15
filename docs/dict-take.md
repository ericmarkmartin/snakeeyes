# Owning a dictionary value across deletion

`client_dict_take` is a Limited API client in
`examples/dictionary/dictionary.c`. It first uses `PyDict_GetItemRef`.
Only a hit leads to `PyDict_DelItem`. The proof covers both API calls,
the local output slot, both status branches and the conditional
`Py_DecRef`.

| What happens | Return | Ownership and error |
| --- | --- | --- |
| Lookup misses | NULL | No exception |
| Lookup raises | NULL | Lookup exception |
| Lookup finds a value and deletion succeeds | First value | Caller owns one strong reference |
| Lookup finds a value and deletion raises | NULL | Drop the strong reference with the deletion exception pending |

Each call may invoke Python callbacks. For example, the query's second
`__hash__` can replace the value already held by the client. The
subsequent deletion removes that replacement, and the client returns the
original value. It can also clear the table or raise, in which case the
client's cleanup may run the original value's finalizer. The postcondition
allows that finalizer to change the dictionary again.

`Runtime/DictTake.v` describes the two calls and conditional release.
`Iris/DictTake.v` proves the composition independently of handle and stack
representation. `wp_take` in `examples/dictionary/Proof.v` specializes it
to the generated C code. Besides the contracts of each API, the proof
requires that the receiver remain a valid deletion target after a hit.
The key need not remain present.

`examples/dictionary/check_dictionary.py` checks ordinary values, Python
`None`, first-call errors, replacement, deletion after removal, and a
finalizer that repopulates the table under a pending exception. This
client performs two distinct operations. It provides no atomicity
guarantee.
