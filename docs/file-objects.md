# File-like callbacks

`Runtime/Effects.v` defines relational sequencing, early failure and
temporary reference cleanup. The laws prove associativity and characterize
both exits from a sequence. Cleanup passes the pending exception to the
release relation and returns its final world. The projection `pending`
agrees by reduction with `Iris/Contract.pending_error`.

`Runtime/FileObjects.v` follows `Objects/fileobject.c` in CPython 3.13.15.
The operation-specific callbacks can be implemented in Python or by a
native extension. The model reuses the object rendering, string, byte
buffer and integer views of other API families.

* `PyFile_FromFd` imports `_io.open`, supplies the descriptor, mode,
  buffering, encoding, errors, newline and truth value of `closefd`, then
  drops the callable. The obsolete name argument is ignored. The callback
  relation includes argument construction and descriptor effects. A client
  needs facts about the actual callable to establish a stream type or OS
  descriptor ownership.
* `PyFile_GetLine` calls `readline` with a size only when it is positive.
  A custom method can ignore that bound. Successful results must contain
  bytes or text. A negative size rejects an initially empty result and
  removes one trailing LF. The shortening effect consumes the original
  reference on both success and failure.
* `PyFile_WriteObject` looks up `write` before converting the value.
  `Py_PRINT_RAW` selects `str` and the default selects `repr`. The method's
  return value is ignored. Every successful lookup, conversion and call
  creates a separate release obligation.
* `PyFile_WriteString` returns immediately on a pending exception. With a
  clear indicator and a valid file it decodes UTF-8 and uses the raw writer.
* `PyObject_AsFileDescriptor` uses an integer directly or calls `fileno`.
  The direct boolean path warns and the method-result path accepts any
  integer. A known ordinary integer in range returns unchanged without
  callbacks. Every successful result is a nonnegative C integer.

`Iris/FileObjects.v` proves the protocol for an echo operation. A
successful read grants a strong reference. The client borrows it for
writing, restores ownership and releases it with any write exception
pending. The binding supplies a rule for testing and borrowing an owned
handle. The generated C proof in `examples/file_objects` instantiates the
protocol, checks the pointer branch, stores the write status and reloads
it after the release. The test suite exercises a failing writer, read and
write ordering, a pre-existing exception, warning promotion, a substituted
`_io.open` callback and a real pipe with both descriptor ownership policies.
