# System dictionary and interpreter options

These operations use the attached interpreter's system dictionary
in CPython 3.13.15 `Python/sysmodule.c`. The model keeps that dictionary
separate from the name `sys` in a module cache or source program.

* `PySys_GetObject` saves and detaches any existing exception. A failed
  UTF-8 conversion or key comparison is reported as unraisable. The
  previous exception is restored and any temporary reference dropped.
  A missing value and a suppressed error both return a null pointer.
  A present Python `None` is an ordinary borrowed object.
* `PySys_SetObject` requires a clear indicator. It interns a key for
  assignment. A null value requests removal with a decoded key.
  Removing a missing key succeeds. A lookup failure propagates. Neither
  form takes ownership of the caller's object.
* `PySys_GetXOptions` reuses a dictionary, including a subclass. On a
  miss or a different value it constructs and installs a fresh dictionary.
  The result is borrowed. The `retained` premise requires the returned
  object to stay alive through the final temporary release. Replacing an
  old non-dictionary value can call its finalizer, which can replace the
  fresh dictionary again. The native test demonstrates this while keeping
  a separate reference to the selected dictionary.
* `PySys_ResetWarnOptions` can discard queued options before startup. In
  the initialized profile it starts with a clear indicator, clears lookup
  failures, leaves missing or non-list values alone and clears existing
  lists in place. Full-slice removal in `Objects/listobject.c` first
  detaches every element, then releases them in reverse order. The rule
  exposes the empty intermediate list. Finalizers can repopulate it.

The generated `client_hold` and `client_hold_options` proofs use
`Py_XNewRef` to promote the current borrow before any intervening call.
The native tests exercise hash collisions, exception preservation,
non-ASCII keys, re-entrant finalizers and a list subclass. An embedded
test calls the reset entry before startup and again after initialization.
