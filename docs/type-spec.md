# Constructing heap types

[TypeSpec.v](../theories/Runtime/TypeSpec.v) describes the four public
constructors taking a `PyType_Spec`. It keeps names, sizes, flags and
ordered slots separate from the explicit metaclass, module and bases.
Only the [C binding](../theories/CAPI/TypeSpec.v) chooses how to represent
those inputs in memory.

## What a successful return proves

The runtime prepares a creation plan, installs the class and returns
a new reference. The rules propagate failure from either stage. The
preparation relation includes warning callbacks, metaclass selection and
base validation. Installation includes allocation, readiness, inheritance,
publication and temporary cleanup. These are obligations for a runtime.

- An explicit bases argument overrides slots. A single class becomes a
  one-element list. When the argument is absent, the `Py_tp_bases` tuple
  wins over `Py_tp_base`, followed by the default object class.
- Only the `PyType_FromMetaclass` path rejects a selected metaclass with
  a custom constructor unconditionally. The older paths can issue a
  deprecation warning, which can become an exception.
- A zero basic size inherits the best base's size. A negative value
  reserves aligned [extension storage](type-info.md). Extending a
  variable-sized base requires the items-at-end condition.
- The class is a ready heap type with the requested module association.
  The contract assumes its structural fields survive preparation and
  publication. Reading a specific function from the declaration requires
  an extra premise that inheritance, special slot fixups and callbacks
  preserve that slot. A future call needs evidence in its own world.

The caller establishes `admissible`, including valid pointer targets,
compatible sizes and safe metaclass behavior. These premises allow the
model to exclude unsafe declarations. The separate `PyType_Ready` rule
also covers a previously unready type supplied by the implementation.
Calling it again after success returns zero without changing the world.

## Registering Box

[The binding](../theories/CAPI/TypeSpec.v) reads a name, a description
and a zero-terminated array. The specification preserves all input
resources, including any additional resources describing methods or
other pointed-to tables. [Native checks](../examples/type_spec/inspect.c)
assert the field offsets and sizes against the Limited API headers.

[Registration.v](../examples/length/Registration.v) checks the generated
`make_box_type` function. The proof starts with the static fields and
the writable pointer cell for slot 45. It checks the offset calculation,
cast and assignment of `box_length`, then applies the `PyType_FromSpec`
contract. `wp_make_registered_box` relates the successful class to the
function body when this assignment survives publication. With that
class fact in the current world, `wp_registered_length_slot` verifies
that `PyType_GetSlot` yields a function returning seven.

The initial global memory, runtime constructor and lookup contracts
remain hypotheses. The [CPython size proof](cpython.md) separately
checks dispatch from an instance given its physical type and method
tables. Connecting allocation and publication of those tables to
the dispatch proof remains open.
