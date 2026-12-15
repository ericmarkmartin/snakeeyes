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

## Keywords

[`PyArg_ParseTupleAndKeywords` and `PyArg_VaParseTupleAndKeywords`](../theories/Runtime/ParseKeywords.v)
use the same output protocol. The name array has empty strings for
leading positional-only parameters, distinct nonempty UTF-8 names for
the rest and a separate null terminator. A `$` boundary following `|`
marks optional keyword-only parameters. A null keyword dictionary is
allowed.

The dictionary view must be stable, with distinct string keys and
inert comparisons between non-string keys and strings. The model
allows key construction to fail at each lookup, including the check
for duplicate arguments. Custom comparisons that can reenter Python
or mutate the dictionary need a richer contract. Exception construction
also accounts for failures while formatting an error.

The order in [`Python/getargs.c`](https://github.com/python/cpython/blob/v3.13.15/Python/getargs.c#L1487-L1756)
matters for callers that recover their C storage after a failed call.

| Format and names | Inputs | Output changes | Result |
| --- | --- | --- | --- |
| `OO`, x y | two positional and one keyword | none | too many arguments |
| `O\|$O`, x y | two positional | first | too many positional arguments |
| `OO`, x y | x positional and x by name | first | missing y |
| `O\|O`, x y | x positional and x by name | first | duplicate x |
| `O\|OO`, x y z | x positional and z by name | first and third | success |

[`run_sparse`](../theories/Iris/ParseKeywords.v) and
[`wp_sparse`](../theories/CAPI/ParseKeywords.v) prove the last row
including failure during either dictionary lookup. The original second
word is preserved in every case. A lookup error keeps the original
third word too. A written pointer on failure carries no liveness claim.

The [generated clients](../examples/parse_keywords/Proof.v) cover
direct and cursor calls. The [native check](../examples/parse_keywords/check_parse_keywords.py)
examines all placements of the required, positional-only and
keyword-only boundaries in two- and three-output examples. It compares
all outputs, even when the call raises, and exercises a non-ASCII
parameter name.
