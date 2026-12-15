# Import hooks and reload

These four contracts target CPython 3.13.15 with an initialized
interpreter, attached thread and clear error indicator. A successful
result supplies one strong reference. The callbacks in the runtime
model can enter Python or call back into a native extension.

## The result of a high-level import

`PyImport_Import` creates an empty list and looks up the current frame's
globals. With a frame it reads `globals["__builtins__"]`. Without one it
imports `builtins` via the [level-based API](import-level.md) and
constructs a fresh globals dictionary.

Dictionary builtins use item lookup for `__import__`. A failure becomes
`KeyError("__import__")` even when a dictionary subclass raised another
exception. Other builtins objects use attribute lookup. The hook gets
the requested name, the same globals twice, the initially empty list and
level zero. The old comment before `PyImport_Import` in `Python/import.c`
mentions a dummy list containing `"__doc__"`. The actual call uses the
list from `PyList_New(0)`.

A successful hook result is released before reading the full name from
the [module mapping](import-cache.md). Its finalizer can even install the
returned value. Absence raises `KeyError`. The `imported` lemma exhibits
that lookup and the ordered releases of globals, builtins, the hook and
the list. It makes no claim the mapping stays unchanged through cleanup.

`PyImport_ImportModule` decodes its C string as UTF-8 and runs the same
operation. `PyImport_ImportModuleNoBlock` first invokes the
[warning protocol](warnings.md) for the 3.13 deprecation. Turning that
warning into an error prevents even the name decoding. On success this
entry has the ordinary import behavior, including potential blocking.

## Reloading and releasing the temporary

`PyImport_ReloadModule` first calls the equivalent of
`PyImport_GetModule("importlib")`. Only a clean miss triggers an ordinary
high-level import. The operation calls the resulting object's `reload`
method and then releases the local reference.

`client_import_reload` composes import and reload. The reusable
`CAPI/WithTemporary.v` rule instantiates the Iris temporary-reference
protocol for the generated branch, loads, stores, calls and return.
A null first result bypasses reload. A successful import is released
even if reload raises, and a successful reload can alias that temporary.

The native test installs custom builtins in a fresh frame and checks
lookup failures, argument identity, finalization, warning priority,
reload fallback and weak-reference expiry. The separate `embed.c` check
imports `sys` with no current Python frame.
