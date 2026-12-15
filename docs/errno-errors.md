# Raising a POSIX error

`Errno.v` gives contracts for `PyErr_SetFromErrno` and its three filename
variants on POSIX. They all return null with a pending exception.
`Runtime/Raise.v` supplies the shared constructor, normalization and
cleanup sequence. The model follows CPython 3.13.15 `Python/errors.c`
and `Objects/exceptions.c`.

The call takes the thread's current error number. If that number is
`EINTR`, a failing signal check supplies the pending exception directly.
After a successful check, the original number still selects the message.
Zero uses the literal `Error`. Other numbers use the locale decoding of
`strerror` with `surrogateescape`. A C filename goes through the filesystem
decoder before reporting the saved number. A failure there bypasses
reporting and installs the decoder's exception.

The positional arguments include the original number and the decoded
message. One supplied filename adds a third argument. Two add a first
filename, an integer zero and the second filename. The contracts require
a first filename whenever the second is present. A Python `None` handle
counts as a supplied argument. The model records the built-in
`OSError` subclass selected by the runtime's error map and its initialized
fields. It leaves the filename fields open for `BlockingIOError` with a
third argument, which can represent a write count. Arbitrary constructors
can raise or return a different exception.

The Iris binding takes an explicit resource for `errno`, shared with the
ASCII number conversion contracts. It gives the resource back with an
unspecified value. An implementation must invalidate knowledge of the
current value across any operation that can change it. These local rules
do not supply a general framing guarantee for C library calls.

`examples/errno_errors` proves that a decimal overflow in `PyOS_strtol`
selects `ERANGE` regardless of the previous number. Its C client invokes
`PyErr_SetFromErrno`, then transfers the resulting pending exception to
the caller as a strong reference and clears the indicator. The native
tests check that path, positional arguments, surrogate-escaped paths,
constructor callbacks and a simulated interrupt during `EINTR` handling.
The signal adapter in `inspect.c` is only test setup.
