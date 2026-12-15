# Rendering via Python special methods

`Runtime/MethodRender.v` specializes the existing `render_model` for the
generic Python method slots in CPython 3.13.15. The C contracts for
`PyObject_Repr`, `PyObject_Str`, `PyObject_ASCII`, `PyObject_Bytes` and
`PyObject_Format` keep their original signatures. A model with a native
slot can still provide its own effect directly.

## Descriptor and method errors

The distinction matters for an object with a failing descriptor. For
example, a class can install this object as its `__repr__` attribute.

```python
class Replacing:
    def __get__(self, target, owner):
        owner.__repr__ = lambda self: "updated"
        raise LookupError("switch repr")
```

The first `PyObject_Repr` clears the lookup exception and produces the
default name and address string. The next call sees the new method and
returns `"updated"`. A failure in the **body** of that method propagates,
including when the exception is another `LookupError`. This is behavior of
the pinned interpreter's generic proxy. It is not a promise about every
native `tp_repr` implementation.

| Operation | After a descriptor getter raises | If the method is missing |
| --- | --- | --- |
| Generic `__repr__` slot | Clear the exception, then build default text | Build default text |
| Generic `__str__` slot | Propagate | Raise a missing-method error |
| `__bytes__` | Propagate | Try buffer or iterable conversion |
| `__format__` | Propagate | Raise a missing-method error |

Missing methods in the table refer to lookup **inside** the selected
path. A type without `tp_str` takes a different path through
`PyObject_Repr`, including another signal check. An exact string can be
returned directly with a new reference. The model tests signals before
choosing either text slot. It enters the display recursion guard before
lookup and leaves it before checking a returned object's type.

The reference paths are `Objects/typeobject.c` in `lookup_maybe_method`,
`lookup_method`, `slot_tp_repr` and `slot_tp_str`, `Objects/object.c` in
`PyObject_Repr`, `PyObject_Str`, `PyObject_ASCII` and `PyObject_Bytes`, and
`Objects/abstract.c` in `PyObject_Format`. The byte and format paths
use `_PyObject_LookupSpecial`, so the profile binds the descriptor
without the direct-call optimization. The method target is released
before inspecting its result. On a type mismatch the operation installs
the exception before releasing the invalid result.

## What the proofs cover

* `Iris/Loan.v` connects a caller handle to logical argument resources.
  A restoring wand returns them to the caller after any callback, with
  separate ownership for a successful result. The pair and nullable
  rules compose the input protocols for formatting.
* `Iris/MethodRender.v` combines method lookup and invocation, recovery,
  guard permits, result validation and publication. Its `publish_display`
  theorem yields `Iris.Representation.render_spec`. `Iris/RenderBytes.v`
  and `Iris/RenderFormat.v` implement the other dispatch rules, including
  validation of the format specifier and the omitted-specifier loan.
* `Runtime/RenderASCII.v` and `Iris/RenderASCII.v` separate the exact
  ASCII result from the copy path. The latter encodes the text, releases
  it, decodes the surviving bytes, and releases those bytes. Either
  conversion can raise. The pinned ASCII encoder implements
  `backslashreplace` internally in `Objects/unicodeobject.c` in
  `unicode_encode_ucs1`. The regression replaces the registered handler
  temporarily and restores it in a `finally` block.
* `Runtime/RenderOverride.v` supplies a concrete class graph and
  transition traces. The descriptor on the class takes precedence over
  decoy instance fields. Its mutation survives the failed binding. The
  second call covers a valid result, a body exception and a wrong result
  type. The default string in the witness stands for one valid address
  representation.
* `examples/representation/Objects.v` specializes the generated C
  wrapper proofs to those traces. `client_repr_twice` holds the first
  result until after calling the second time on the original receiver.
  It drops the first reference on either exit. `Iris/ReuseInput.v` and
  `CAPI/WithTemporary.v` prove this pattern for arbitrary operations
  including a failing first call. The original temporary-as-receiver
  rule remains a specialization.

These are conditional implementation results. The runtime still
provides the primitive effects and their ownership proofs. In particular,
callbacks must return with the matching guard depth, a retained empty
specifier needs a valid loan, and the ASCII representation test must
agree with the code points. The copy proof needs the encoder's precise
replacement bytes, preservation of independently held outputs across
cleanup, and agreement of the copy trace with the model's `ascii_copy`
effect. The finite graph demonstrates possible dispatch traces. It does
not instantiate a complete heap or prove the CPython source functions.

## Native reproduction

Run the following inside `nix develop` from the repository root.

```sh
out=$(mktemp -d)
cc -std=c11 -shared -fPIC $(python3-config --includes) \
  examples/representation/representation.c -o "$out/representation.so"
python3 examples/representation/check_representation.py "$out/representation.so"
python3 scripts/check-stable-abi.py "$SNAKEEYES_ABI_MANIFEST" "$out/representation.so"
```

The tests cover descriptor failures, replacement between calls,
propagated body exceptions, target and invalid-object finalizer order,
the non-ASCII conversion, and releasing the first result while the
second call's exception remains pending.
