# Registering a built-in module

`PyImport_AppendInittab` has a startup contract. CPython 3.13.15
`Python/import.c` lines 2401–2465 checks that the runtime table has
not been initialized. A late call invokes `Py_FatalError`. The returning
rule requires the exclusive pre-initialization table resource. It never
requires a running thread or a Python exception indicator.

This profile accepts a non-null pointer to an ASCII name with no embedded
NUL and a live function pointer of type `PyObject *(*)(void)`. The startup
resource records the ordered entries. A successful call transfers a
read share of the name to that resource, as the table copies the pointer.
The initializer capability is persistent. The table authorizes future
use of the code while the callback's behavior remains a separate proof
obligation. The model does not yet expose reclamation through teardown.

The C binding computes table capacity from `size_t` on the LP64 target.
Both the new entry and a trailing null sentinel have to fit. Allocation
can still fail. Failure returns −1, preserves the old entries and gives
the name share back. Success returns zero. Each call changes the table
independently.

`client_pair` splits a single name share and registers two callbacks
for that name. Return 1 means the first registration failed, −1 means
only the first succeeded, and zero means both succeeded. On a fresh
built-in load, `create_builtin` keeps the last matching entry in its
scan. The proven selection rule concerns this scan, outside cache hits.

The native `embed.c` test checks that registration runs neither callback,
that the second callback runs exactly once on import, and that a fresh
interpreter can use a different registration after shutdown. The Python
test isolates an intentional late call in a child with core dumps disabled
and checks the fatal diagnostic and termination signal.
