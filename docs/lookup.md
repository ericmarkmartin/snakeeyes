# Lookup and dictionary keys

`Runtime.Lookup.optional_lookup` distinguishes three answers, a hit, a miss,
and a pending exception. In CPython 3.13.15, the receiver determines how to
tell the last two apart.

* For an exact dictionary, `PyMapping_GetOptionalItem` calls
  `PyDict_GetItemRef` directly. If a key's `__hash__` or `__eq__` raises
  `KeyError`, that exception propagates. A missing entry has a distinct
  return value.
* For a dict subclass and other mappings, the function calls
  `PyObject_GetItem` and clears `KeyError`, including exceptions raised by
  callbacks. See `Objects/abstract.c`, lines 204–220.
* The ordinary attribute route clears `AttributeError`. Specializations for
  generic attribute lookup, types and modules can detect a miss internally.
  See `Objects/object.c`, lines 1283–1348.

A model supplies `direct_lookup` for optimized routes. The default slot
route uses `get`, classifies the exception and accounts for clearing it.
The equation `dictionary_route` identifies a direct probe with the storage
relation from `Runtime.Dictionary`. A client must supply this evidence to use
`wp_optional_exact_dict`. Being a dictionary subclass alone is insufficient.

For string keys, `PyMapping_GetOptionalItemString` decodes the UTF-8 key
before dispatch and drops the temporary afterwards
(`Objects/abstract.c`, lines 2358–2374). The equation in
`Iris.Names.routes_to_dict` therefore concerns the world **after decoding**.
Registration of a handler under the name `strict` can make invalid input
run Python, mutate the dictionary and produce a usable key.
`Runtime.Names.utf8_payload` relates an object to its decoder input.
A proof of literal byte fidelity also needs evidence about decoding.

`Iris.Keyed` shares the receiver and key loans, ownership of returned
references, and the protocol for borrowed results between object and string
keys. `CAPI.Keyed` implements the optional result through a caller-supplied
slot. A hit initializes the slot with an owned reference. Both a miss and
an exception initialize it with null. The checked presence tests preserve
the distinction, while legacy presence tests can report through the
unraisable hook and return false after a callback failure.

The `dictionary` example proves another path to an owned result.
`PyDict_GetItemWithError` returns a borrow valid in the resulting world.
The client immediately calls `Py_XNewRef` with that borrow, preserving any
pending exception. `Iris.Dictionary.run_promote` proves the composition for
any backend. The C proof supplies only the evaluation order and storage
for the generated function.

Native checks in `examples/lookup` and `examples/names` compare exact
dictionaries with subclasses on failing hash and equality callbacks. They
also check exception identity, unraisable reporting, slot initialization
and reentrant decoding. The handler and hook are restored on exit.
