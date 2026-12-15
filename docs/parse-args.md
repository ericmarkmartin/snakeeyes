# Parsing object arguments

[ParseArgs](../theories/Runtime/ParseArgs.v) models the `O` format unit
in CPython 3.13's `Python/getargs.c`. A successful conversion writes a
borrowed reference to the original object. Passing Python `None` writes
the address of `None`. Omitting an optional argument leaves the C slot
alone, even when its previous bytes were uninitialized.

## Positional input

* `PyArg_Parse` treats its input as one object. With `O`, a tuple input
  produces the tuple itself. The compatibility path checks the minimum
  and maximum counts and rejects the newer optional form.
* `PyArg_ParseTuple` and `PyArg_VaParse` read tuple elements. A bad
  tuple or argument count rejects the call before any output changes.
  `tuple_equiv` connects their object-only action to
  `PyArg_UnpackTuple` at the same bounds.
* `PyArg_UnpackTuple` accepts a nullable diagnostic name and explicit
  nonnegative ordered bounds. The caller provides space for the maximum
  count. Only the actual tuple elements are written.

The format profile has required units followed by optional units after
`|`, with a possible function name or error message suffix. Up to eight
units fit the implementation's local cleanup array. The count bound
excludes a separate allocation failure. The model records the reason for
an error and delegates exception construction to the runtime. It assumes
valid initialized tuple elements and a stable view of their addresses.

## Ownership

The [Iris contract](../theories/Iris/ParseArgs.v) returns the input
loans and the output storage on both paths. Only successful writes yield
live borrows. The [Caesium binding](../theories/CAPI/ParseArgs.v)
uses exclusive pointer-sized cells and preserves each untouched word.
The caller can supply arbitrary previous contents of the right size.
`write_position` and `unwritten_position` describe individual words.

The [client proof](../examples/parse_args/Proof.v) follows a stack slot
from allocation through `PyArg_ParseTuple` to `Py_XNewRef`. The success
path reads the slot and obtains a strong reference to the sole element.
The failure path returns null with the exception pending and never reads
the slot. The [native tests](../examples/parse_args/check_parse_args.py)
drop the tuple, then check the lifetime of the returned object with a weak
reference.

The [variadic projection](variadic.md) specializes the direct calls.
For `PyArg_VaParse`, the pinned implementation uses `va_copy`. The
original cursor is returned active on both paths. A native observer
checks this by reading the first output pointer after the call.
