# Source lines and syntax locations

The contracts cover `PyErr_ProgramText`, `PyErr_SyntaxLocation` and
`PyErr_SyntaxLocationEx`. Their declarations are in CPython 3.13.15
`Include/pyerrors.h`, lines 244–253.

## Source lines

`Runtime/SourceLine.v` selects a one-based line from the observed file
bytes. It converts CR and CRLF to LF, preserves embedded NUL bytes,
includes a trailing newline when present, and skips preceding lines in
full. The requested line is limited to 999 bytes. On the first line a
UTF-8 BOM is removed after that limit. The decoding step receives the
detected encoding or the default UTF-8 and the replacement error policy.
File access, encoding detection and codec callbacks are model parameters.
A NULL filename or nonpositive line yields a NULL result and a clear
indicator for calls starting with no exception.

### A CPython 3.13.15 discrepancy

`Doc/c-api/exceptions.rst`, lines 357–371, specifies a NULL result with
no pending exception on failure. On the pinned interpreter, a tokenizer
error can accompany either return value. The regression test writes the
five bytes `ef bb bf 5d 0a` to a file and calls `PyErr_ProgramText` with
an initially clear indicator. `inspect_text` in
`examples/syntax_location/inspect.c` immediately takes the pending
exception with `PyErr_GetRaisedException`, before building a Python pair
from the two independent results.

| Input | Line | Returned value | Pending exception |
| --- | --- | --- | --- |
| UTF-8 BOM followed by `]\n` | 1 | `"]\n"` | `SyntaxError` |
| Same file | 2 | NULL | `SyntaxError` |
| `# coding: latin-1\n]\n` | 2 | `"]\n"` | `SyntaxError` |
| `]\n` with no BOM or encoding cookie | 1 | `"]\n"` | None |

In `Parser/tokenizer/file_tokenizer.c`, lines 427–470,
`_PyTokenizer_FindEncodingFilename` can return an encoding even if
tokenization encounters an error. In `Python/errors.c`, lines 1917–1974,
`_PyErr_ProgramDecodedTextObject` clears the probe's error on the
fallback path where it got no encoding. A non-NULL encoding bypasses
that cleanup. The error can survive both a successful line decode and
a missing target line. The model keeps a possible returned reference
and the exception indicator separate, and `clean_detection` proves the
stronger result when the probe leaves no pending error. This observation
concerns the tested CPython release and is not an assumption about other
implementations or versions.

To reproduce from the repository root, run these commands in the
project's Nix development shell.

```sh
d=examples/syntax_location
out=$(mktemp -d)
cc -std=c11 -shared -fPIC $(python3-config --includes) \
    "$d/syntax_location.c" "$d/inspect.c" -o "$out/lines.so"
python3 "$d/check_syntax_location.py" "$out/lines.so"
```

## Updating a pending exception

The location setters require an existing pending exception. In
`Python/errors.c`, lines 1726–1868, the byte-filename wrapper decodes a
non-NULL filename before detaching that exception. A failed decode clears
the indicator before entering a routine that expects an exception. The
`usable` precondition therefore requires successful decoding that preserves
the pending instance. A NULL filename needs no additional assumption.

The implementation detaches the original exception while it attempts
line, column and filename updates. An omitted or negative column becomes
Python `None`. A missing column integer also falls back to `None`, while
failure to allocate the line number skips the assignment. A filename
triggers a source line lookup. The mixed source and pending-error case
uses a distinct assignment protocol. In the absence of text, any
diagnostic is cleared. When the exact type differs from `SyntaxError`, the setter
also tries to supply `msg` and `print_file_and_line` if they are missing.

The composed `client_capture` proof shows that taking the exception after
annotation yields a strong reference to the original instance with a
clear indicator. Native tests cover rejected attribute writes, failing
stringification and the tokenizer-error path on a built-in SyntaxError.
