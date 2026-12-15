# Attribute writes and descriptor mutation

`Runtime/MethodChange.v` and `Iris/MethodChange.v` give item, attribute
and descriptor mutations a shared rule. A setter receives a key and a
value. A deleter receives only a key. A Python `None` object is a value.
Any successfully returned Python object is accepted and released before
reporting success. Release may call other code. An exception skips this
step because the failed call supplied no result.

## Preparing the name

In CPython 3.13.15, `PyObject_SetAttr` obtains a temporary reference to
the name and interns it before dispatch. `PyObject_DelAttr` goes through
the same operation. See `Objects/object.c` and `intern_common` in
`Objects/unicodeobject.c`.

`Runtime/AttributeWrite.v` permits the implementation to keep the source
name or to supply an equal exact string. The `exact_name` projection
describes immutable exact strings. `preserve_subclass` proves identity
preservation when that projection returns no text. An intern-table
operation can have effects. The model leaves the table and its lifetime
policy to the implementation.

## Choosing the writer

`Iris/AttributeWrite.v` distinguishes an absent attribute slot from a
present one. On the latter path the runtime acquires the name and chooses
a Python method, generic instance writer or another implementation. Each
branch must justify its own preconditions. Both exits release the
temporary name. `Iris/WriteLoan.v` returns all original argument loans
and connects the operation to the existing assignment and deletion
contracts for arbitrary handle representations.

The Python writer resolves `__setattr__` or `__delattr__` on the receiver's
class. The generic writer can select a data descriptor instead. In that
case the descriptor is the receiver of `__set__` or `__delete__` and the
target instance is the first explicit argument. `Iris/DescriptorWrite.v`
roots a selected Python descriptor through the call and the release of
its result. The remaining cases use the existing generic instance
storage and native setter semantics. These contracts leave the
implementation of missing-slot errors, interning and individual
callbacks as separate obligations.

## Replacement during a setter

In `Runtime/SetterOverride.v`, a descriptor replaces itself on the class
and returns a fresh object. Releasing that result can observe the newly
installed descriptor. Only then is the old descriptor released. The
next deletion calls the replacement, which raises. The corresponding
Iris proof allocates the result, retires both temporary objects and
retains the exception root during descriptor and name cleanup.

The generated clients in `examples/mutation/Setters.v` cover both calls
and a separate case where a hook returns the name itself. The result
and temporary name each require release. The native tests also check
that an equal exact string can be substituted while a `str` subclass
keeps its identity.
