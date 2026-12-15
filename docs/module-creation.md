# Creating an extension module

`PyModule_Create2` and `PyModule_FromDefAndSpec2` share a declaration,
a mutable definition header and the method installation protocol. The
target is the initialized, GIL-enabled 3.13.15 build. The direct clients
take an arbitrary C `int` version. The two Stable ABI clients prove that
the generated code supplies `PYTHON_ABI_VERSION` (3). CPython accepts
either 3 or `PYTHON_API_VERSION` (1013). Other versions run a warning
operation that can reenter Python and fail.

## Storage and callbacks

`Runtime.ExtensionDef` separates the declaration from the numbering
model in [ModuleDef](module-def.md). A declaration includes an optional
method table, optional slots, state size, name, documentation and
lifecycle hooks. A non-null, immediately terminated array is distinct
from a null pointer. The model treats the code identities as abstract.

`CAPI.ExtensionDef.declaration` pins the fields from offset 40 through
the end of a 104-byte definition. It includes the names and strings,
the method table, a 16-byte slot array with a sentinel, and persistent
callback obligations supplied by the binding. Create and execute entries
require callable, non-null code addresses. The supported interpreter and
GIL values are the documented constants. Unknown nonzero tags outside
the range 1–4 are represented explicitly. The native header checks and
the generated layout theorem agree on all offsets. `published_slots`
also gives the pointer view used by [StateModules](state-modules.md).

The caller supplies the mutable header separately. Both exits return
the header for the resulting world. A failed call can leave a previously
uninitialized definition numbered. The runtime and callbacks have to
preserve the static storage and satisfy the reentrant effect relations
in the model. The proof of a particular callback body, including any
traversal and finalization code, is a separate obligation.

## Two paths through Objects/moduleobject.c

In lines 199–254, single-phase creation checks import readiness, assigns
the index, checks the version and rejects any non-null slot array. A
matching dotted package context is consumed as in
`Python/import.c`'s `_PyImport_ResolveNameWithPackageContext`. A positive
state size allocates zeroed memory. Methods and documentation are
installed before the definition is linked. The `single_linked` lemma
exposes this last update on success. Errors after allocation drop the
temporary module with the original exception pending.

In lines 256–439, multi-phase creation first assigns the index and
looks up `spec.name` once. Its UTF-8 C prefix is used for diagnostics.
The original object is retained through version checking, slot scanning,
the interpreter compatibility check, creation, method installation and
documentation. A negative state size, unknown slot or duplicate create,
interpreter or GIL slot fails before any creator runs. Multiple execution
slots are allowed. They wait for `PyModule_ExecDef`.

A custom creator returns a candidate and an independent exception
indicator. A silent failure and a value with a pending error both lead
to a diagnostic. In the latter case the prior error is the cause. A
module receives its definition and starts with no state. The intended
custom-creator profile returns fresh modules or objects whose state can
safely be reset. A non-module must request no positive state, traversal,
clear, free or execution callbacks. Both kinds of object use the saved
specification name for their bound methods. The common exit drops the
name before any rejected candidate. Finalizers can affect the world at
both releases.

The native tests exercise both accepted versions, promoted and ignored
version warnings, slot validation, custom factories, name failures,
method ownership, state allocation, cause chaining and the order of
destructors. They run in the main interpreter. Subinterpreter admission
and package context are modeled separately without changing the test
process's import machinery.
