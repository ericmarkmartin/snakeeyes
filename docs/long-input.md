# Sized decimal parsing in PyNumber_Long

CPython 3.13.15 calls `PyLong_FromString` from two length-aware wrappers in
`Objects/longobject.c`. See `_PyLong_FromBytes` and
`PyLong_FromUnicodeObject`. An embedded zero terminates the C string passed to
the worker. The wrapper must still check the size of the logical input.

`Runtime.LongInput.whole` runs the base-10 worker on this prefix and inspects
both the answer and the position the worker wrote through its end pointer.
The two outputs distinguish these paths.

* With no position, a worker error such as the digit limit or a failed decimal
  helper survives. Syntax errors write a position.
* A success consuming the full size transfers the integer reference.
* A shorter success releases its provisional integer before diagnosing the
  original input. This can run a finalizer.
* A syntax failure keeps the old error pending until the wrapper reports its
  own diagnostic. This may replace a Unicode decoding error on a bytes prefix.
  Formatting the original Unicode object can invoke its `__repr__` and fail.

The Unicode wrapper releases a second reference to the transformed text
immediately after parsing. This reference can denote the input itself.
The bytes wrapper uses at most the first 200 input bytes to build its
diagnostic. A borrowed or mutable store must justify a stable byte snapshot
through the worker and any subsequent diagnostic. The abstract model assumes
this snapshot. It gives no physical memory guarantee for an arbitrary
exporter.

The success and failure characterizations in `Runtime.LongInput` are
bidirectional. `Runtime.LongCheck` proves the limit, syntax, helper failure
and partial success cases. It separates the integer payload from exact type
and arithmetic correctness. Up to 6000 decimal digits a successful native
parse gives both conclusions. Longer inputs may use a replaceable Python
helper as described in [the numeric dispatch model](number-long.md).
For Unicode, reading a payload after the temporary is released requires
stability of that observation.

`Iris.LongInput.implement_checked` composes a parser, release service and
diagnostic service. It threads the pending exception and the original root,
consumes the extra ASCII root on either exit, and passes a fresh ownership
claim to the caller only for a successful result. `realize_checked` shows
that realizable component bindings give a realizable wrapper.

`check_long_diagnostics` in `examples/conversion/check_conversion.py`
calls the generated client's C source on strings, bytes, byte arrays and
memory views. It exercises both overwritten and preserved exceptions and
observes a replaced helper's temporary being finalized before a raising
`__repr__`. The test restores the process-wide parser and digit limit.

## Text selection and normalization

After numeric slots and the special `__trunc__` lookup have declined,
`Runtime.LongText` selects the text, direct binary or buffer path. Bytes
and byte arrays share the direct path. The text path follows
`_PyUnicode_TransformDecimalAndSpaceToASCII` in `Objects/unicodeobject.c`.
An ASCII representation gains another reference to the same object. Otherwise
a temporary holds transformed characters. Allocation can fail. Characters
below 127 are copied unchanged and the worker checks its own ASCII whitespace
set. Higher whitespace becomes a space, decimal characters become ASCII digits,
and an unrecognized character produces a final question mark.

`Runtime.DecimalSyntax` proves that a successful decimal parse cannot contain
this question mark. Thus a successful parse accounts for every code point,
even when the transformation can shorten malformed inputs. The proof bounds
the number of digits by the original character count. The 6000-character
client rule follows without an extra premise on the parser's internal literal.

`Runtime.DecimalChars` uses the 68 zero positions from the pinned Python
3.13.15 Unicode 15.1 database. Its two decimal lemmas prove both directions
of the table lookup. To reproduce the exhaustive comparison of that table
against the installed database, run this Python in the project development
shell from the repository root.

```python
from pathlib import Path
import re, unicodedata as u
assert u.unidata_version == "15.1.0"
s = Path("theories/Runtime/DecimalChars.v").read_text()
data = s.split("Definition zeroes : text :=", 1)[1].split("].", 1)[0]
starts = [int(n) for n in re.findall("[0-9]+", data)]
digits = {base + i: i for base in starts for i in range(10)}
assert len(digits) == 680
assert all(digits.get(n) == u.decimal(chr(n), None) for n in range(0x110000))
```

`Iris.LongText.implement_decimal` reads the surface from the current world
and composes retention, allocation, the checked parser and the exporter
operation. A binding implementing the projection must supply the actual
storage flag and data. The allocation service receives the expected transformed
spelling and returns a root. Concrete storage correspondence remains a
binding obligation.

The generated `client_long` proof in `examples/conversion/LongInput.v`
assumes the numeric route is `OtherInput` and the lookup found no truncation
descriptor. It proves rejection of embedded zeroes and the ordering of the
ASCII release, provisional integer release and final error. It also computes
the exact answer on success for a mixed-script input with a sign, underscore,
Arabic-Indic and fullwidth digits and non-ASCII whitespace. A successful answer
is an exact integer with payload −42. The proof keeps the possibility of an
exception, including allocation failure. `check_decimal_characters` exercises
that input and several malformed ones.

## Copying from an exporter

Objects outside the text and direct binary families reach
`PyObject_GetBuffer` with `PyBUF_SIMPLE`. CPython 3.13.15
`Objects/abstract.c` implements the following paths in `PyNumber_Long`.

* Acquisition failure leads to a fresh type diagnostic, even when an exporter
  raised its own exception. The report service receives the pending error.
* A successful export stays active while `PyBytes_FromStringAndSize` copies
  its contents. Allocation failure still releases the export.
* The parser sees the saved bytes. On either exit the wrapper drops its copy
  before releasing the descriptor. A temporary integer for a rejected prefix
  is dropped earlier, before the bytes diagnostic.

`Runtime.BufferScope` and `Iris.BufferScope` give a reusable rule for this
pattern. The worker borrows the active descriptor and its export ticket.
`Iris.Scratch` introduces a fresh local cell and recovers its storage on both
exits. The buffer's provider may differ from the source object. On release
the model looks up the provider's current slot with the current pending error
and preserves that error through the callback.

`Runtime.BufferSnapshot` and `Iris.BufferSnapshot` use the existing
`Codecs.input_call` copy rule for the exact number of bytes advertised by
the descriptor. Reading a simple view requires evidence for a contiguous
image with initialized bytes. The copy profile samples that image immediately
before its allocation service. A binding must justify that the service sees
those bytes. Later callbacks may change the exporter without changing the
saved spelling. The three conversion paths share one parser through
`Iris.LongBuffer.implement_input`.

`examples/conversion/LongBuffer.v` derives contracts for the generated client.
These retain the effects of reporting an acquisition error, releasing a view
after a failed copy and releasing both temporaries after a prefix parse.
Reading a successful integer's payload after cleanup requires stability of
that integer across the two releases. It requires no stability assumption
on the exporter's contents across the parser.

`check_buffer_snapshot` mutates the original export from a Python decimal
helper. Finalizing the rejected integer then changes the release method.
The error reports the original bytes and the newly selected release method
observes the changed bytes. `check_buffer_conversion` tests a failing acquire
and release exceptions on both exits. As in `releasebuffer_call_python` in
`Objects/typeobject.c`, an exception in `__release_buffer__` reaches the
unraisable hook and the parse result survives. The worker proofs use the
abstract buffer and codec contracts. These native scenarios check concrete
callback behavior separately.
