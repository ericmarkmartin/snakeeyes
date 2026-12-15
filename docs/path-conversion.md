# Filesystem path conversion

`PyOS_FSPath` accepts a string or bytes object directly, including subclasses,
and returns a new reference to the same object. This path does not inspect
`__fspath__`. For other objects the runtime model separates special-method
lookup from the method call. Either can run Python code. CPython 3.13.15
replaces lookup failures with a type error but propagates exceptions from
the call. The model includes release of the bound method and any ill-typed
return value.

The two argument converters both start with this resolution. A matching
representation passes through unchanged. `PyUnicode_FSConverter` encodes
text to bytes. `PyUnicode_FSDecoder` decodes bytes to text. The model uses
the existing filesystem codec operations. A runtime that establishes
`utf8_escape` can additionally reason about UTF-8 with the built-in
`surrogateescape` policy. Other platform or handler choices remain abstract.

Both converters check the complete output for embedded zeros before
publishing a strong reference. Their return values follow the converter
protocol in `Include/modsupport.h`.

| First argument | Return code | Effect on the caller's pointer slot |
| --- | --- | --- |
| Object, success | `Py_CLEANUP_SUPPORTED` | Install a new reference to a zero-free path. |
| Object, exception | `0` | Preserve the old bytes, which may be uninitialized. |
| C null, cleanup | `1` | Consume the existing reference, release it and clear the slot. Preserve the pending exception. |

The output slot must be writable, and the caller must account separately
for any prior reference it held. Passing Python's `None` invokes conversion
and may raise. A C null first argument is valid only for cleanup.

`examples/path_conversion` verifies two uses of a local slot.
`wp_check_path` calls cleanup only on the successful branch and proves that
the accepted bytes contained no NUL. `wp_decode_path` transfers the decoded
reference to its caller or returns null on failure. The native checks
exercise special-method dispatch, errors, reference counts and the exact
slot contents after failure and cleanup.
