# Command-line entry points

[`Py_Main` and `Py_BytesMain`](../examples/main_program/main_program.c)
accept a counted argument vector including the program name. The client
starts with a dormant host. The [Iris contract](../theories/Iris/MainProgram.v)
requires a returning invocation, which excludes fatal configuration
failures, process exits during execution and termination by a signal.

## Arguments

Both calls use the [same program relation](../theories/Runtime/MainProgram.v).
The wide entry consumes wide strings. Byte arguments use the configured
locale decoder. `bytes_equiv` proves equality of the program relations
when decoding produces the same wide strings. The proof leaves locale
selection and filesystem encoding to the host.

The [C binding](../theories/CAPI/MainProgram.v) requires writable
pointer slots and read shares of the original strings. The public
contract permits replacement of array entries. `previous_argument`
recovers a loan of an original string after the call without relying on
its old position in the array.

The model handles a first `-c` or `-m`, standard input, ordinary script
names, help and a lone version option. Other option sequences use the
implementation's configuration relation. For `-c` it appends a newline
to the source, replaces the source argument with `-c` in the program's
argument list and leaves subsequent options for the program. The
[usage-error proof](../examples/main_program/Proof.v) shows that a
missing command returns 2 without starting the interpreter.

## Exit status

The execution relation includes signals, import hooks, program execution
and interactive work. The implementation must supply facts about it
to prove the exit code of a particular program. After execution the
[embedding teardown](embedding.md) determines whether either Python
stream flush failed. The [main routine](https://github.com/python/cpython/blob/v3.13.15/Modules/main.c#L830-L888)
uses 120 on a flush failure. An unhandled keyboard interrupt takes
precedence. The Linux fallback is 130 when the signal path returns.
The C result is an `int`, so a negative return code can still be
observed by the embedding application.

Global path storage is cleared both on a configuration exit and after a
full run. The finalizing flag depends on which path ran. The
[native checks](../examples/main_program/check_main_program.py)
exercise both entry points from fresh processes, including a requested
exit status overridden by a flush failure. The [embedding test](../examples/main_program/embed.c)
also reuses one process for wide and byte calls and an early version exit.
