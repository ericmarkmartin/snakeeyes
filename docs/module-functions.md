# Installing module methods

`PyModule_AddFunctions` obtains a strong reference to the current module
name once, walks a non-null sentinel-terminated `PyMethodDef` array and
releases the name on either exit. Even an empty array requires a
successful lookup. This follows CPython 3.13.15
`Objects/moduleobject.c:171–198` and lines 525–536.

Each entry is checked for `METH_CLASS` and `METH_STATIC` before calling
the shared C-function constructor. The method receives the target as
its bound self and the captured name as its module attribute. Assignment
uses `PyObject_SetAttrString` semantics. A module subclass can intercept
the assignment or change its name during the walk. The temporary
function reference is released even when the setter raises.

`partial_install` identifies a failed name lookup or the completed
prefix and the first failing entry. There is no rollback. The model keeps
each intermediate world, including effects of setters and release
callbacks. Native tests cover a class-method rejection following a
successful entry, a malformed flag combination, duplicate names, a
setter that raises, and a rename that leaves later methods with the
original captured name.

The binding uses a pinned static table and persistent code contracts.
The public call requires an actual terminator even when no methods are
installed. `client_error` immediately takes the indicator after the call.
Its proof uses the shared `StatusCapture` rule to obtain an owned error
or NULL and a clear indicator while retaining the complete installation
trace.
