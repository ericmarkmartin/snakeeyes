# Class lookup and generic attribute access

A logical object has a class and a map of named strong edges.
[Class lookup](../theories/Runtime/Attributes.v) examines the class
first, then searches the suffix of its method resolution order (MRO).
The runtime supplies this order, including any metaclass customization.
Computing or changing that order is outside these rules.

## Reading and writing

`PyObject_GenericGetAttr` bypasses the receiver's overrides of
`__getattribute__` and `__getattr__`. A descriptor can still invoke
arbitrary Python code. For a ready type and a name whose lookup is
known to be pure, the following rules apply in order.

1. A class attribute with both a getter and a setter invokes its getter.
2. An instance attribute supplies its value.
3. A class attribute with a getter invokes that getter. A class
   attribute without a getter supplies the attribute itself.
4. Missing attributes produce an exception.

A setter alone intercepts writes while still allowing an instance
attribute to win on reads. A deletion request is distinct from
storing the Python object `None`. An ordinary store commits its new
value before dropping a displaced reference.

The model's `plain_name` projection is evidence for the relevant
probes, including dictionary access. A Unicode name alone does not
suffice. Hashing or comparing a key can invoke user code, and even a
lookup can require allocation. The general relations cover these
effects when the binding lacks evidence for exact dispatch.

The [Iris rules](../theories/Iris/Attributes.v) can retain a selected
value or descriptor before handing control to a callback. A root
preserves liveness. A subsequent lookup may choose another target.
The [Caesium binding](../theories/CAPI/Attributes.v) supplies the C
calls, reference handles, null encoding and status results.

The [write and read client](../examples/attributes/Proof.v) returns
immediately on a write failure. After success it reads in the resulting
world. `wp_set_get_fresh` proves that a fresh store followed by a plain
lookup with no class entry returns a new reference to the stored object.
The [native tests](../examples/attributes/check_attributes.py) also
exercise a setter that raises, a getter that raises after a successful
write, and a finalizer that changes the field before the read.

## Dictionary storage

Direct clients pass a null context, as specified for the
[generic dictionary getter](https://docs.python.org/3.13/c-api/object.html#c.PyObject_GenericGetDict).
The getter may materialize a dictionary. A dictionary setter may need to
prepare the storage slot before rejecting deletion or a non-dictionary
value. The commit precedes release of the old dictionary.

The setter requires `replace_allowed` from the runtime. For example, the
native replacement tests use `types.SimpleNamespace`, which has separate
dictionary storage. In a local test on CPython 3.13.15 an ordinary heap
instance with inline values exposed the new dictionary through
`PyObject_GenericGetDict` while attribute lookup still saw the old value.
The pinned [generic setter](https://github.com/python/cpython/blob/v3.13.15/Objects/object.c#L1847-L1881)
writes the dictionary slot directly. Python's
[instance descriptor](https://github.com/python/cpython/blob/v3.13.15/Objects/typeobject.c#L3312-L3323)
uses a distinct path for managed dictionaries. The contract does not
infer permission to replace storage from a successful dictionary read.

## Special methods

Implicit special-method selection skips the instance map. In
[the length client](../examples/length/Method.v), fractional facts
identify the class and its `__len__` entry. A separate premise covers
binding that method, calling it and converting the result. This lets
the client obtain an exact length without saying anything about an
instance attribute of the same name. Native length slots can instead
use the [CPython dispatcher proof](cpython.md).
