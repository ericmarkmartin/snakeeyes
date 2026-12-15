# Initializing static module definitions

`PyModuleDef_Init` is the boundary between a static definition with
`PyModuleDef_HEAD_INIT` and its first use as a Python object. The pinned
GIL-enabled x86-64 CPython 3.13.15 implementation returns the same address,
preserves a pending exception and takes a fresh process-wide index only
when the previous index was zero. Calling again after assignment leaves
the state unchanged. This is the initialized-interpreter profile, with
`PyModuleDef_Type` ready and a representable next index. The general API
documentation allows an error return. The pinned body in
`Objects/moduleobject.c:47–56` has no such branch under these premises.

The numbering model uses one serialized observation of the process
counter at the atomic increment in `Python/import.c`. The `fresh` and
`distinct` lemmas separate the newly assigned index from preexisting
indices. The model does not assume an assignment can never be reset by
the loader. Static definition lifetime, interpreter readiness and
synchronization are premises of the API binding.

## Header and return value

On this target `PyObject_HEAD_INIT` starts the static reference count
at 4294967295. Although `PyModuleDef_Init` calls `Py_SET_REFCNT(def, 1)`,
the immortal check in `Include/object.h` preserves that count. The
client gets back its header storage and a value pointing to the same
object. No fresh ownership obligation is introduced. The unaccessed
`m_init`, `m_copy` and declaration fields can be framed separately.

The proof of `client_repeat` gives two successive calls the single-call
contract. `client_index` then demonstrates how to read a definition's
assigned index through the generated nested C layouts. The returned
integer is positive and equals the old index or the incremented counter.
Native checks compare those layouts against the installed headers and
test two static records, the actual type, the reference count and
exception identity.
