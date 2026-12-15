# The interpreter's module cache

The five module-cache entries assume an initialized interpreter, attached
thread, and installed modules mapping. The CPython implementation in
`Python/import.c` uses the interpreter's stored mapping. Rebinding an
attribute called `sys.modules` does not by itself establish a replacement
for that stored mapping.

| Entry | Successful result |
| --- | --- |
| `PyImport_GetModuleDict` | Borrowed modules mapping, pending error preserved |
| `PyImport_GetModule` | Strong reference on a hit, clean null on a miss |
| `PyImport_AddModuleRef` | Strong reference to an existing or newly installed module |
| `PyImport_AddModuleObject` | Borrowed reference after a weak-reference liveness check |
| `PyImport_AddModule` | The same borrowed operation with a UTF-8 name |

## Callbacks during lookup

The exact dictionary path in `Objects/abstract.c` propagates a key
comparison exception, including `KeyError`. Other mappings may report a
miss via `KeyError`. The model temporarily retains the mapping while
performing the lookup. A cached Python `None` is a real strong result
from `PyImport_GetModule`.

For another object, CPython 3.13.15 reads `__spec__` and checks the truth
of `_initializing`. A true value invokes the import lock helper. The
runtime then looks up the name again. A replacement or removal gives a
clean miss. This can happen without a second thread because an attribute
lookup or truth test can mutate the cache. The `revalidated` lemma shows
that a successful non-`None` result appeared at both lookups. An error in
initialization or revalidation drops the original reference and invokes
the traceback trimming effect.

## Addition

The insert path reuses the module model's constructor and the ordinary
item-write operation. An existing module is reused. A nonmodule value is
released before constructing a replacement. Dotted names do not require
the construction of intermediate packages. A mapping can ignore a write,
so the borrowed entry creates a weak reference, drops the temporary strong
reference, and checks whether the target survived. A dead target reports
an error. The strong entry can return its own reference directly. A later
mutation requires a fresh proof of liveness before promoting any borrow.

## A checked fallback

The reusable `Iris/OptionalObject.v` and `CAPI/OptionalObject.v` rules
separate a nullable strong-result protocol from the test of the exception
indicator. `client_get_or_add` returns a hit directly, including Python
`None`. After a null pointer it calls `PyErr_Occurred` and propagates a
pending exception. Only a clean miss calls `PyImport_AddModuleObject`,
then `Py_XNewRef` acquires the result in the same world. The proof
requires pointer-test capabilities for owned objects and the pending
exception type.

The native test installs temporary entries in the module table. It covers
replacement from a `__spec__` property, removal from a truth callback, a
lock-helper call, a failing key, invalid UTF-8 and the distinct behavior
of lookup and addition on a nonmodule. Its adapter promotes every borrowed
result returned to ctypes.
