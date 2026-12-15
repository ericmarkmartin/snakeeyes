# Static method definitions

A `PyMethodDef` describes code, the byte strings for the name and
optional documentation, and a combination of flags. A function object
keeps the original pointer to this record. Returning exclusive permission
for the table to the creator would allow the table to disappear while
a callback can still use it.

The [C binding](../theories/CAPI/MethodDef.v) gives a sufficient static
storage protocol for the LP64 layout. It owns the fields at offsets
0, 8, 16 and 24 and the strings they name. It permits four padding bytes
before `ml_doc`. Those bytes are never read. A table ends with an entry
whose name pointer is null. The binding checks only that field in the
terminator. A separate, persistent code obligation lets the implementation
supply the callback contract appropriate for each record.

[`publish_method`](../theories/CAPI/MethodDef.v) places a fraction
of the storage in an [Iris invariant](../theories/Iris/StaticStorage.v).
Each reader can split out a fresh share while leaving a smaller positive
share behind. The reader can therefore perform several non-atomic loads
after closing the invariant. `method_agree` proves that readers of one
definition agree on the code address and the flags. Reclamation of
dynamically managed method tables would need a separate lifetime rule.

[Calling conventions](../theories/Runtime/MethodDef.v) are logical
values. Code identities are parameters of the model. In the Python 3.13
binding the call bits distinguish the following cases.

| Flags | Callback inputs after self | Dispatch |
| --- | --- | --- |
| `METH_VARARGS` | Argument tuple | Call slot |
| `METH_VARARGS \| METH_KEYWORDS` | Tuple and optional dictionary | Call slot |
| `METH_NOARGS` | Null pointer | Vectorcall |
| `METH_O` | One object | Vectorcall |
| `METH_FASTCALL` | Values and count | Vectorcall |
| `METH_FASTCALL \| METH_KEYWORDS` | Values, positional count and optional keyword names | Vectorcall |
| `METH_METHOD \| METH_FASTCALL \| METH_KEYWORDS` | Defining class, values, positional count and optional keyword names | Vectorcall |

`check_method` follows the [CPython constructor](https://github.com/python/cpython/blob/v3.13.15/Objects/methodobject.c#L44-L114).
Only the last case requires a defining class. The flags for class,
static and coexistence behavior are separate. The constructor's mask
check does not establish that a C function has the right prototype or
that a definition is suitable for module registration.
