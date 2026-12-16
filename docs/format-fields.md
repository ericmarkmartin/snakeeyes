# Typed Unicode formatting

Consider `PyUnicode_FromFormat("%R:%S", x, x)`. The first callback
can change the object, replace a method or raise. Each successful
conversion also produces a temporary string. Releasing that string can
change the state used by the next callback.

The [generated clients](../examples/unicode_format/unicode_format.c)
cover direct calls and the `va_list` entry point. The
[retry proof](../examples/unicode_format/Retry.v) uses an object whose
first `repr` mutates it and raises. Its next `repr` returns `"R"` and
its `str` checks that the temporary has already been released.

| Path | Events visible in the model | Result |
| --- | --- | --- |
| Direct first call | Enter `repr`, abandon writer | NULL and a lookup error |
| Retry succeeds | Clear that error, enter `repr` again, release the temporary, enter `str` | One owned reference to `"R:S"` |
| Retried write fails | Clear that error, enter `repr` again, release with the allocation error pending, abandon writer | NULL and the allocation error |

[FormatScenario](../theories/Runtime/FormatScenario.v) proves an equivalence
for each trace. It exhibits the result and excludes other outcomes in
that model. The [C proof](../examples/unicode_format/Proof.v) also works
for an unknown object. It preserves the input loans and uses the actual
state after each callback. Each occurrence of the same object needs a
usable loan. The rules do not duplicate an exclusive permission.

Other consumers handle the same rendering error differently. A
[formatted exception or warning](formatted-errors.md) leaves it pending.
[Stream formatting](sys-output.md#typed-unicode-fields) restores the
original indicator and releases the rendering error.

## From arguments to fields

[FormatSyntax](../theories/Runtime/FormatSyntax.v) parses an ASCII
format into literals, escaped percents and conversion tokens.
[FormatFields](../theories/Runtime/FormatFields.v) pairs the tokens
with values and distinguishes literal bounds from bounds supplied by
`*`. A negative dynamic width selects left alignment. Width and
precision arguments precede the operand.

| Field | Input and treatment |
| --- | --- |
| `d i u o x X` | Promoted integers with optional `l ll z t j` modifiers. Decimal, octal and hex digits, sign, zero padding and alignment are computed. |
| `c` | One Unicode code point, including zero and surrogates. Out-of-range ordinals raise. |
| `p` | A pointer whose printed form comes from the binding. |
| `s ls` | Limit bytes or wide input units, decode, then pad in characters. Narrow data uses UTF-8 with replacement. |
| `U` | Borrow a Unicode object and limit its code points. |
| `V lV` | Consume both pointers. Read the fallback only when the object pointer is NULL. |
| `R S A` | Dispatch through the existing object representation, string and ASCII operations. |
| `T N` | Use the current class or a supplied type object. `#` selects the colon separator. `T` releases its class reference after lookup. `N` rejects a non-type. |

A precision of one applied to `"é"` produces U+FFFD with `%.1s` on
UTF-8 input and U+00E9 with `%.1U` on a Unicode object.
[FormatNumber](../theories/Runtime/FormatNumber.v) proves a digit
round trip for 64-bit magnitudes. [The numeric client](../examples/unicode_format/Numbers.v)
proves the contents of successful `%zd=%zu/%X/%i` results and checks
the combination of the signed minima and unsigned maxima.

[FormatRead](../theories/Runtime/FormatRead.v) proves exact consumption
of an argument stream. The [Caesium reader](../theories/CAPI/FormatReader.v)
recovers physical chunks from the bytes, promoted argument types and
values. Two valid descriptions of that call produce the same chunks.
[Unpacking](../theories/CAPI/FormatUnpack.v) computes the dynamic bounds
and tests the actual pointer in a `%V` pair. Neither an abstract
object identity nor the contract for its methods appears in a chunk.

## Writing and releasing

[Writer](../theories/Runtime/Writer.v) describes the initialized prefix
and which object, if any, can supply each write. A successful execution
records every fragment in order. A failure occurs either at finish or
at one identified operation after a completed prefix. A failed write
can leave partially changed private storage. The
[Iris protocol](../theories/Iris/Writer.v) requires enough ownership to
abandon it. A reentrant call gets a separate private writer.

[Borrowed objects](../theories/Iris/WriterHandle.v) return their handle
after a write. For a [temporary](../theories/Iris/WriterString.v), the
read permission comes with a way to recover the root needed for release.
The [step rules](../theories/Iris/UnicodeSteps.v) use both protocols.
The [Caesium specialization](../theories/CAPI/UnicodeDispatch.v) and
[link theorems](../theories/CAPI/UnicodeLink.v) derive both API contracts
from a reader, these services and a proof that the entry implements the
resulting program. CPython's Unicode writer body and allocator remain
implementation obligations.

## Cursor lifetime and evidence

The [cursor](os-print.md#passing-a-va_list) stays active on both exits
of `PyUnicode_FromFormatV`. A [shared retry rule](../theories/CAPI/Retry.v)
checks that both generated calls reload the same arguments. The caller
must establish the second call in the state left by clearing the first
error. This is also the rule used by the [list-pop client](../examples/list_pop/Retry.v).
A preserved cursor alone cannot restore transferred object ownership.

The [native tests](../examples/unicode_format/check_unicode_format.py)
check callback order, invalid results, two successive failures,
truncation, dynamic padding and physical cursor reuse. A separate
[full-header probe](../examples/unicode_format/probe.c) refuses an
allocation after the second `repr`. The probe holds its own reference,
checks the extra reference at that allocation and checks that it was
released on exit. It also checks the count at the subsequent `str` call
on the successful path.

## Scope

The profile follows CPython 3.13.15 on the pinned Linux ABI, in
`Objects/unicodeobject.c` around `unicode_fromformat_arg` and
`PyUnicode_FromFormatV`. It requires a matching promoted type for
each argument, terminated C strings, sensible bounds and an initially
clear indicator. Signed precision reserves room for a minus sign.
Unsigned `t` values stay within the positive range of `ptrdiff_t`,
including zero. Negative dynamic precision is excluded. The pinned
implementation assigns it a distinct internal value, `-2`, whereas
omitted precision uses `-1`. Malformed formats are outside the typed
contract. The native tests exercise some of those errors separately.
The [single-string rules](formatted-objects.md) remain available.
