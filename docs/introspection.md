# Directory, alias and diagnostic clients

The [introspection clients](../examples/introspection/introspection.c)
use CPython 3.13.15's Limited API. Each contract has a
[language-independent Iris rule](../theories/Iris/Introspection.v)
and a [C binding](../theories/CAPI/Introspection.v).

## Getting a directory

`PyObject_Dir` takes either a null pointer or a live object. With null
it acquires the current frame's locals, obtains the mapping's keys and
releases the temporary. With an object it uses
[special-method lookup](methods.md) for `__dir__` on the class.
An attribute of that name on the instance cannot shadow the lookup.
The method can be implemented in Python and return any iterable.
Materializing a list can invoke the iterator, and releasing the
temporary can invoke further code.

[The rules](../theories/Runtime/Introspection.v) take the input to the
list sort **after** those actions. On success the client owns the
result, whose entries are a permutation of that snapshot. The ordering
itself depends on the comparison callbacks supplied by the sort model.
A failed sort releases its temporary list with the error pending. The
native tests exercise exceptions in lookup's selected method, iteration
and comparison, plus duplicates and an instance override.

## Generic aliases

[Alias.v](../theories/Runtime/Alias.v) models `Py_GenericAlias` with
generic allocation, a tuple check and installation of the origin and
arguments. An existing tuple or tuple subclass supplies its own
identity. A non-tuple goes into a newly packed singleton. The origin
can be an arbitrary object. The vectorcall choice uses the then-current
origin and the type parameter cache starts empty.
[wp_reuse_tuple](../examples/introspection/Proof.v) derives the precise
identity guarantee given tuple evidence valid after allocation.
If packing fails, the incomplete alias is released. Both this case
and the failed sort use [on_error](../theories/Runtime/OnError.v).

## Function labels

`PyEval_GetFuncName` unwraps a bound method. A Python function's name
uses the existing UTF-8 buffer contract. A lone surrogate can cause an
encoding exception, and a successful buffer may contain embedded zero
bytes. A C function supplies its method definition's name. Other objects
use their type name.

`PyEval_GetFuncDesc` chooses `()` for methods and Python or C functions,
and a leading space followed by `object` for everything else. An arbitrary
object with a call slot can therefore receive the latter suffix.
`wp_desc_first` dereferences the first byte of a borrowed buffer, returns
the read permission and restores the same pending indicator.
