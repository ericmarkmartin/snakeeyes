# Built-in codec error handlers

The [handler model](../theories/Runtime/CodecErrors.v) uses the same
exception identity and clipped positions as the field clients. Strict
sets the pending exception through `PyErr_SetObject`. Recovery returns
a new tuple containing replacement text and the position to resume at.

| Handler | On a supported error |
| --- | --- |
| `PyCodec_IgnoreErrors` | Return empty text and the clipped end. |
| `PyCodec_ReplaceErrors` | Return one U+FFFD for a decode error. For encoding or translation, emit one question mark or U+FFFD respectively per position. |
| `PyCodec_BackslashReplaceErrors` | Escape the selected bytes or code points using two, four or eight hexadecimal digits. |
| `PyCodec_XMLCharRefReplaceErrors` | Encode each selected character as a decimal XML character reference. |
| `PyCodec_NameReplaceErrors` | Use a Unicode name when available and a backslash escape otherwise. Loading the name database may invoke Python code. |

XML and name replacement accept encoding errors only. Unsupported error
types and missing or ill-typed input fields can raise. For handlers that
copy the input, the caller establishes that the clipped span is ordered
and in bounds, with enough arithmetic range for the complete replacement.
That condition excludes copying from an empty input, whose clipped start
is −1. Ignore and decode replacement only need the clipped end.

The [generic Iris rules](../theories/Iris/CodecErrors.v) state these
obligations independently of machine pointers. The
[C binding](../theories/CAPI/CodecErrors.v) supplies the integer bounds
and ownership of the result. The [composed proof](../examples/codec_errors/Proof.v)
shows that setting a raw decode end followed by ignoring the error
returns the clipped position, subject to successful tuple construction.
