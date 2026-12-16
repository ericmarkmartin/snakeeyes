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


## Classifying an entry without retaining it

[client_module_status](../examples/import_cache/import_cache.c) calls
`PyImport_GetModule` and returns 1 on a hit, 0 on a clean miss and −1
with the same pending exception on failure. The generated C body uses
the [shared classifier](../theories/CAPI/OptionalStatus.v). Its
[language-independent rule](../theories/Iris/OptionalCheck.v) admits
a world-changing release of the returned reference. The checked
operation also specializes to propagating presence in the public
lookup model when the discard effects agree.

[CacheStatus](../theories/Runtime/CacheStatus.v) proves both directions
between the effect and the following cases. Every lookup includes its
own release of the temporary reference to the mapping.

| First observation | Later event | Additional reference handling | Status |
| --- | --- | --- | --- |
| Miss | No second read | None | 0 |
| Stored Python `None` | No second read | Client releases the stored value | 1 |
| Other object | Same identity at recheck | API releases the second occurrence, then the client releases the first | 1 |
| Other object | Removal | API releases the first occurrence | 0 |
| Other object | Replacement | API releases the replacement, then the first occurrence | 0 |
| Error | No second read | Original error propagates | −1 |
| Other object | Initialization or recheck error | API releases the first occurrence with the error pending, then trims the traceback | −1 |

[CacheReplay](../theories/Runtime/CacheReplay.v) specializes the proof
when each relevant observation has a known result in its own world.
The releases can still have several possible outcomes. In particular,
[wp_replaced](../examples/import_cache/Rechecked.v) proves a clean miss
even when the first object's finalizer installs a third entry. The
native test observes the replacement's reference count during this
finalizer. A separate hash callback removes the first object and raises
during the second read. The test checks that the finalizer ran and that
the same exception reached Python.

These are client proofs under the module-cache and release contracts.
The effects of initialization, foreign calls and finalizers remain
parameters of that model.

## A nested initialization check

An [optional scope](../theories/Runtime/OptionalScope.v) releases a
temporary only when the lookup returned a strong reference. The
[Iris rule](../theories/Iris/OptionalScope.v) keeps the input loan
separate from the temporary. A miss can supply a default such as false.
An error acquiring the temporary bypasses both the body and the release.
Once acquired, the temporary is released on either exit of the body
while preserving its result and pending exception.

[CacheInitialization](../theories/Iris/CacheInitialization.v) constructs
the initialization binding from two such scopes. The outer one reads
`__spec__`. The inner one reads `_initializing` and runs the truth
test. The implementation releases the flag first and the specification
second. A true result triggers a call to the wait helper with the name.
The implementation releases any returned object before returning the
name and module loans. All three references can be
aliased. The proof counts a separate ownership resource for each
successful acquisition.

[CacheAccess](../theories/Runtime/CacheAccess.v) and the
[generated client specializations](../examples/import_cache/Callbacks.v)
reduce a known execution to its individual primitive effects, evaluated
at each callback's actual entry state. The native tests exercise the
order used in `Python/import.c` and `Objects/moduleobject.c` of CPython
3.13.15. In the success case the flag finalizer installs a transient
entry, the specification finalizer restores the original through a weak
reference, and the wait result's finalizer installs a replacement.
The original stays alive until the second lookup has observed the
change. Two other runs cover a helper that removes the entry then
raises, and a truth test returning an invalid type. The latter reaches
the releases with a pending error and never calls the wait helper.
