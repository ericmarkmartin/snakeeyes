# Unicode output in CPython

The [`sysformat` extraction](../scripts/generate-cpython-runtime) takes
`sys_format`, `sys_pyfile_write_unicode` and the current thread getter
from the preprocessed CPython 3.13.15 translation unit for
[`Python/sysmodule.c`](https://github.com/python/cpython/blob/v3.13.15/Python/sysmodule.c#L4102-L4249).
The two channels share one implementation. Its caller supplies a
stream key, a C `FILE *`, the format and an active argument cursor.

The generator checks the function signatures against the original
declarations and checks the layout of each subobject on the way to the
interned `write` identifier in `_PyRuntime`. Its object header starts
at byte 73768. No fields of `FILE` are exposed. As in the
[exception formatter](cpython.md#formatting-a-pending-exception), the cursor is only forwarded.
The generator compares the optimized assembly before and after
projecting the adjusted parameter to a pointer. It takes the address
of the static helper for that check so that the compiler emits it.

## Writing to a Python stream

[SysFile.v](../implementations/cpython/SysFile.v) checks the actual
`sys_pyfile_write_unicode` body. A failed lookup passes a null file
pointer. The helper returns −1 without reading the method name.
A failed method call also returns −1. On success the helper decrements
the result, even if it aliases an argument, then returns zero.

[SysFormatBinding.v](../implementations/cpython/SysFormatBinding.v)
uses the same [reference transfer](../theories/Iris/MessageProduction.v)
for the message, the stream and the method result. At each successful
return the implementation needs evidence that the live object has its
expected address. This is a CPython-specific premise. The shared
[stream contracts](sys-output.md#typed-unicode-fields) refer to objects
without choosing a pointer representation.

## Fallback and cleanup

[SysFallback.v](../implementations/cpython/SysFallback.v) starts from
the exception raised by lookup or by `write`. The code clears it
before calling `PyUnicode_AsUTF8`. A null return skips `fputs`,
leaving the conversion error pending. A successful return passes the
borrowed address and the original file pointer to `fputs`. Its return
code is ignored.

[SysCleanup.v](../implementations/cpython/SysCleanup.v) proves the
common cleanup path. It follows the translated `Py_XDECREF` test on the
file and then the decrement of the message. Even when the method has
redirected output, cleanup uses the original lookup result.
[SysFormatFrame.v](../implementations/cpython/SysFormatFrame.v)
accounts for the four parameters and five locals, including the saved
exception. Both encodings of a null pointer allowed by Caesium pass
unchanged through the saved exception slot.

## From the cursor to the shared contract

[SysRoute.v](../implementations/cpython/SysRoute.v) joins the paths
through the translated helper. The status decides whether to use the
fallback. The file reference survives until both paths meet at cleanup.
[SysFormat.v](../implementations/cpython/SysFormat.v) checks the
`sys_format` body from its thread lookup to the final restore, including
the early exit when formatting fails.

The theorem [`wp_stream_cursor`](../implementations/cpython/SysFormatApi.v)
derives the shared typed output contract for this body. It uses the
translated thread getter and write helper. Its premises describe
thread access, reference and exception management, Unicode construction
from the argument cursor, stream lookup, calling `write`, obtaining a
UTF-8 view and calling `fputs`. The caller recovers its input loans
and the original exception in the world left by the final release.
The proof starts with an active cursor. The variadic wrappers that
open and close it are outside this theorem.
