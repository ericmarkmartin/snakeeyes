# CPython C function objects

The [C function contracts](c-functions.md) expose an abstract callback
identity, a calling convention and an optional receiver. The proofs here
connect those contracts to CPython 3.13.15's `Objects/methodobject.c`.

## Reading a builtin

[CFunction.v](../implementations/cpython/CFunction.v) proves
`wp_PyCFunction_GetFlags`, `wp_PyCFunction_GetFunction` and
`wp_PyCFunction_GetSelf`. These cover the exported Stable ABI functions
and their inline helpers. The proofs link to the three generated C
forwarders in
[CFunctionClients.v](../implementations/cpython/CFunctionClients.v).

* [CFunctionCheck.v](../implementations/cpython/CFunctionCheck.v)
  verifies the common guard and both return paths. It proves equality
  of the shared control-flow graph to each generated function. The
  extracted `PyObject_TypeCheck` calls `Py_IS_TYPE` and `Py_TYPE`.
  Exact matches skip `PyType_IsSubtype`. For other types the layout
  supplies a [family view](../implementations/cpython/TypeChecks.v),
  which requires the subtype call to match the abstract test.
* [CFunctionFields.v](../implementations/cpython/CFunctionFields.v)
  follows `m_ml` to a [registered method](method-definitions.md). It
  opens the existing storage invariant for a fresh fraction of
  `ml_flags` or `ml_meth`. A static method returns null without reading
  `m_self`, even if it retains a hidden receiver.
* [CFunctionView.v](../implementations/cpython/CFunctionView.v)
  specifies the physical resources that an interpreter must supply.
  These include the type test, the method pointer, the registered
  definition and, when visible, the stored self field. A non-null
  exposed self must be live in the current world.

For a wrong receiver, the proof follows the call to
`_PyErr_BadInternalCall` and returns -1 for flags or null for a pointer.
The helper contract includes the exact source filename and the generated
line number. On success a null self has a clear exception indicator.

## Calling the retrieved pointer

`wp_known_direct` uses the generated `client_direct` and both pointer
getters. The caller supplies evidence for `METH_O` and a proof of the
retrieved callback's contract. The client saves both results in local
slots, reloads them and calls the function pointer. Its argument and
the exposed self may be different objects.

`wp_exact_echo` proves a complete case starting from method cells and
an exact type pointer. It publishes the method with the generated
`client_echo` as its code. The callback invokes the verified
`Py_IncRef`, `Py_XINCREF` and `Py_INCREF` bodies. The result is the
argument pointer with one additional logical root, the argument
reference preserved and no pending exception. The physical count may
saturate as described in [reference counts](reference-counts.md).
`wp_registered_echo` handles later calls using the returned view.

The exact case needs no subtype, error-handler or external callback
contract. It assumes the initial heap, type and object identities, the
method cells and the linked function entries. The registration survives
the call. Its backing storage stays pinned.

## Extraction

The `cfunction` mode of
[generate-cpython-runtime](../scripts/generate-cpython-runtime) checks
the prototypes, callback type, sizes and field offsets against the
pinned headers and reduced declarations. It removes three disabled
assertions and names the filename literal. It retains the
`METH_STATIC` bit test and the ordinary C control flow. Calling
convention evidence remains a premise since Caesium's pointer
representation alone does not establish a C prototype.
