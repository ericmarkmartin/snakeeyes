# Module namespaces and reference transfer

The [runtime model](../theories/Runtime/Modules.v) records the module's
dictionary and two optional pointers for a native definition and module
state. The latter are abstract in the [Iris contracts](../theories/Iris/Modules.v).
The [Caesium binding](../theories/CAPI/Modules.v) interprets them as
addresses. A live module can return a null pointer for either one with
no exception. The dictionary and private pointer rules require evidence
of a valid module. They preserve the incoming error indicator.

## Construction and metadata

A new plain module starts with its specified name. Its documentation,
package, loader and spec initially contain Python `None`. A filename
is absent. `PyModule_New` first decodes the caller's UTF-8 name.
`PyModule_NewObject` takes an object directly.

`PyModule_GetDict` borrows the dictionary. Name and filename getters
read entries directly, bypassing attribute overrides. Missing and
non-string entries can raise, and dictionary lookup can itself fail.
The object getters give the caller a new strong reference. The UTF-8
getters lend read access to a terminated buffer. The proof must return
the read fraction to recover the runtime before making another call.
The byte view permits embedded NULs. A surrogate can cause encoding to
fail even when retrieving the string object succeeded.

## Adding objects

| API | On success | On failure |
| --- | --- | --- |
| `PyModule_AddObjectRef` | Retain the caller's input | Retain the caller's input |
| `PyModule_AddObject` | Consume one reference | Return that reference |
| `PyModule_Add` | Consume one reference | Consume one reference |

With a valid module and a null input, an existing exception propagates.
The operation reports an error if the indicator was clear. A release can
run a finalizer, including when the dictionary already held another
object at the same key. The model accounts for such effects before the
next call.

[`wp_add_owned`](../examples/modules/Proof.v) starts with a contract for
the legacy `PyModule_AddObject` and a contract for `Py_DecRef`. It proves
that checking the result and releasing the input only on failure
implements the full `PyModule_Add` contract. The [native adapter](../examples/modules/inspect.c)
supplies the appropriate references and inspects pending exceptions.
The [tests](../examples/modules/check_modules.py) cover lookup by name,
UTF-8 failures, module subclasses and re-entrant dictionary replacement.

Integer and string constants first construct a value and transfer the
result to the consuming operation. `PyModule_AddType` prepares the type
and uses its short name. These operations write into the dictionary.
`PyModule_SetDocString` uses attribute assignment, which can dispatch
to a module subclass's setter.
