# Compiling expressions through the Limited API

`Py_CompileString` accepts two NUL-terminated byte strings and a start
symbol. Its contract preserves both read fractions. It returns a strong
reference to a top-level code object or null with an exception. Source
bytes remain opaque to the logic. The filename uses the shared filesystem
decoder, so it need not be a valid UTF-8 string.

The model follows CPython 3.13.15 `Python/pythonrun.c`,
`Parser/peg_api.c` and `Python/symtable.c`. Filename decoding precedes start
validation. For a recognized start the runtime allocates an arena, issues
the `compile` audit event, parses, and attempts code generation. The model
orders cleanup of the arena and the decoded filename on both exits.
Parsing, code generation and audit callbacks can change the world or
raise exceptions.

| Start in `Include/compile.h` | Value | Result for valid input |
| --- | --- | --- |
| `Py_single_input` | 256 | Interactive code |
| `Py_file_input` | 257 | Module code |
| `Py_eval_input` | 258 | Expression code |
| `Py_func_type_input` | 345 | Parser accepts signatures, then the compiler rejects them |

The last case matters because this entry always uses default flags.
It cannot request an AST-only result. In the pinned runtime, a well-formed
signature reaches a `RuntimeError`, while a malformed signature can raise
`SyntaxError` during parsing. A start outside this table takes the invalid
start path after successful filename decoding. The proof rules guarantee
failure for both a signature and an unknown start while retaining earlier
failures.

## A compile-and-run client

`wp_run` proves the generated body of `client_run`. It branches on the
compiler result, calls `PyEval_EvalCode` with null locals on success, and
releases the temporary code even if evaluation raises. The proof recovers
both C strings, the borrowed globals argument, and the strong result or
pending exception. The `accepted` lemma connects the code object's filename
to the decoded filename and supplies the zero-argument, zero-free-variable
shape required by [evaluation](evaluation.md). The caller must show that
the globals object remains a valid dictionary mapping across a successful
compilation. Contents may change during the audit event.

Native checks cover all start modes, filesystem decoding, source encoding
cookies, C-string truncation, audit rejection and both error branches.
A weak reference to the executing code object checks that the temporary
strong reference has been released.
