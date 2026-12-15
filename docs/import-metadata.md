# Import bytecode metadata

CPython 3.13.15 implements two similarly named queries with different
lifetimes and failure behavior in `Python/import.c` lines 2528–2553.

`PyImport_GetMagicNumber` requires an initialized interpreter and clear
exception state. It reads `_bootstrap_external` on the interpreter's
bootstrap object and then `_RAW_MAGIC_NUMBER` on that result. The
external object is released before `PyLong_AsLong` converts the value,
and the value is released after conversion. Attribute access, the
integer index protocol and both releases can change the world.

The pinned default header bytes `f3 0d 0d 0a` represent 168627699 in
little-endian order. The `known_magic` rule proves a particular value
given stable attribute lookups, a representable integer payload and
inert releases. Python can replace either attribute. A legitimate
integer of −1 produces the same C result as a missing attribute or
conversion failure. The generated indicator client checks
`PyErr_Occurred` after the query. The native adapter records both outputs
before ctypes sees the pending exception.

`PyImport_GetMagicTag` exposes a non-owning static C string. The build
tag in `Python/sysmodule.c` uses the implementation name followed by
the major and minor versions. CPython 3.13 supplies `cpython-313`.
Changing `sys.implementation.cache_tag` leaves this storage untouched.
The generated comparison client passes a read share to
`PyOS_mystricmp`. An embedded check uses the pointer before startup,
during execution and after shutdown.
