# CPython C function objects

The [C function contracts](c-functions.md) expose an abstract callback
identity, a calling convention and an optional receiver. The proofs here
connect those contracts to CPython 3.13.15's `Objects/methodobject.c`.

## Constructing a builtin

[CFunctionNew.v](../implementations/cpython/CFunctionNew.v) proves
`wp_PyCMethod_New` against the shared `WithClass` contract. The
[exported wrappers](../implementations/cpython/CFunctionWrappers.v)
supply the omitted null arguments for `PyCFunction_NewEx` and
`PyCFunction_New`. [Five generated clients](../implementations/cpython/CFunctionNewClients.v)
cover all three exported functions and both forwarding macros.

* [CFunctionSwitch.v](../implementations/cpython/CFunctionSwitch.v) proves
  that the six-bit mask and seven cases implement `convention_of`.
  It follows the fallthrough between the two varargs cases. Both
  store a null vectorcall pointer. The other cases select one of five
  vectorcall entry addresses. Their bodies remain outside this proof.
* [CFunctionClass.v](../implementations/cpython/CFunctionClass.v)
  connects the second flag test to the selected calling convention.
  [CFunctionError.v](../implementations/cpython/CFunctionError.v)
  follows all three rejection paths, including the load of `ml_name`
  for bad flags. It requires the SystemError global, exact message
  bytes and contracts for `PyErr_SetString` and the fixed-shape
  `PyErr_Format` adapter.
* [CFunctionAlloc.v](../implementations/cpython/CFunctionAlloc.v)
  handles the 56-byte function and 64-byte method layouts. An allocation
  failure returns null with the allocator's exception pending. A method
  retains its defining class before storing `mm_class`.
  [CFunctionWrite.v](../implementations/cpython/CFunctionWrite.v)
  initializes the weak-reference list, definition, self, module and
  vectorcall fields. The retain proofs use the translated
  `_Py_NewRef`, `_Py_XNewRef`, `Py_XINCREF` and `Py_INCREF` bodies.

`wp_method_physical` gives the result before logical publication.
Success returns a tracked object, all initialized cells and one
retained reference for each non-null input. This includes a hidden
receiver on a static method. The two [GC contracts](../implementations/cpython/CFunctionStorage.v)
cover `_PyObject_GC_New` and `_PyObject_GC_TRACK`. The former supplies
the initialized type pointer and exclusive storage for the writes.
The latter consumes the GC resources while the proof keeps the object
fields separate. [GC allocation and tracking](cpython-gc.md) proves
both contracts for the physical representation of these builtins.

## Publishing the object and calling it

[CFunctionHeap.v](../implementations/cpython/CFunctionHeap.v) instantiates
the publication update with the [function table](../theories/Runtime/FunctionStorage.v),
the object graph, a multiset of roots and the physical reference counts.
It requires a fresh identity with count one, no prior outside references,
a live class with the selected type address, and a fractional witness
that the static type's low count is saturated. It keeps other outside
counts fixed. This witness covers the additional type edge without a
physical increment. [LinkCounts.v](../implementations/cpython/LinkCounts.v)
proves that installing the fields transfers the retained roots into
incoming graph edges with the same multiplicities. Two fields holding
the same object contribute twice.

`wp_counted_method` and `wp_counted_new` in
[CFunctionInstall.v](../implementations/cpython/CFunctionInstall.v)
use that heap interpretation for the exported method constructor and
the two-argument client. The resulting ownership includes the new root,
table entry, physical fields and registered definition.
[CFunctionOpen.v](../implementations/cpython/CFunctionOpen.v) converts
an ordinary builtin into a reusable getter view while keeping its
remaining fields and root. It obtains the type pointer's liveness from
the saturated count share. This exact-type proof excludes the larger
method layout, whose getter check also needs a subtype proof.

[The round trip](../implementations/cpython/CFunctionRoundtrip.v)
starts with a physical `PyMethodDef` for `METH_O`, the generated
`client_echo` entry and references for the arguments. `wp_create_echo`
publishes the definition and runs the generated `client_method`
with a null class. [This specialization](../implementations/cpython/CFunctionOrdinary.v)
only needs the GC helper contracts. The flag and class checks rule out
both diagnostic calls. On allocation failure the result is null with
the pending exception. On success the exact returned pointer can be
passed to `client_direct` using the resources already established.
[The call proof](../implementations/cpython/CFunctionEcho.v) returns
the argument pointer with an additional root and the builtin view
available for later calls. The theorem composes two client calls using
nested weakest preconditions. It leaves the resulting roots owned by
the caller. Deallocation and cycle collection are separate obligations.

[GCFunctionAlloc.v](../implementations/cpython/GCFunctionAlloc.v)
proves the same round trip starting with the raw allocator contract
and the physical GC representation. It derives header and payload
permissions from the contiguous allocation and uses the verified
insertion into the generation-zero list.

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

The `cfunctionnew` mode extracts all three constructors and checks
the flag constants, both object layouts, the helper prototypes and the
five vectorcall signatures. It names the three message literals.
The bad-flags branch has a single variadic call. The generator checks
its exact source shape and compares the native object code before and
after introducing an inline adapter. The translated unit uses an
external fixed-arity adapter. The native comparison is a regression
check, and the proof assumes the adapter's contract. It does not model
variadic-call semantics.
