# Constructing and calling a built-in function

The [generated clients](../examples/c_functions/Proof.v) use all three
constructors. `PyCFunction_New` and `PyCFunction_NewEx` each have a
function form and a macro form in the Python 3.13 Limited API. Parentheses
select the exported functions. The ordinary spellings expand to calls
to `PyCMethod_New` with explicit null arguments. The proofs give each
pair the same contract.

## Object and definition lifetimes

The [runtime model](../theories/Runtime/CFunctions.v) records a
[method definition](method-definitions.md), the original self argument,
an optional module value and an optional defining class. A successful
constructor returns one strong reference. Invalid flags, a mismatch
between a method and its defining class, and allocation failure have
separate rules. The class argument, when present, must denote a type.
The check of call flags alone cannot establish that the code is callable
at the declared signature.

The [storage proof](../theories/Iris/FunctionStorage.v) installs the
record and its edges in the object graph. A single incoming root can
witness repeated fields. A callable keeps a strong edge to each field
even when its static flag makes the public self accessor return null.
The definition itself has a static lifetime in this binding.

[ObjectTable](../theories/Iris/ObjectTable.v) is a reusable Iris resource
for payloads with a view as ordinary object records. Its authoritative
map is tied to the heap. Fractional observations agree about the payload.
Allocation creates a root for the object, promotion can create a root
for one of its edges, and retirement consumes the full record and checks
for incoming references. This example only models the initial stored
values. A runtime allowing changes to `__module__` must update both the
payload and its heap edges.

## Reading and invoking the callback

All three getters report a system error on a wrong receiver. With known
function evidence, `PyCFunction_GetFlags` and `PyCFunction_GetFunction`
give the stored flags and the code address. `PyCFunction_GetSelf` gives
a borrow in the current world or null with no error. The C client
`client_direct` stores and reloads both the function pointer and this
potentially null self argument before making an indirect call.

`wp_direct` requires evidence for the `METH_O` convention and a callback
contract. This direct call bypasses Python's ordinary argument validation
and recursive call guard. `wp_direct_echo` discharges the callback
contract using the generated `client_echo` body and the `Py_IncRef`
specification. The resulting call preserves both inputs and returns
a strong reference to the argument with the exception indicator clear.

The [native checks](../examples/c_functions/check_c_functions.py)
exercise the seven supported dispatch conventions through CPython, call
the retrieved pointer for the known echo function, and verify retention
of a hidden self using a weak reference. The [adapter](../examples/c_functions/inspect.c)
checks the field offsets and flag values with the native compiler.
