# Warning delivery

The contracts cover `PyErr_WarnEx` and `PyErr_WarnExplicit` under the
initialized-interpreter profile. They require a warning category or
NULL, which selects `RuntimeWarning`. A successful zero result means the
operation completed. It can indicate either display or suppression.
A failure returns −1 with the resulting exception pending.

`Runtime/Warnings.v` decodes the message as UTF-8. `PyErr_WarnEx` takes
a positive stack level. With an external top frame, it skips internal
importlib frames while walking back. An internal top counts every
frame. Going beyond the stack selects `<sys>` and line zero. The setup
callback handles frame globals and creation of the warning registry.

The explicit call decodes a required filesystem path and an optional
UTF-8 module. A missing module is derived by removing a trailing
`.py` from the filename, preserving the directory prefix. An empty
filename yields `<unknown>`. NULL and a Python `None` object both
disable the local registry. An invalid registry raises. Class
construction occurs before suppression checks and can execute Python
even for a warning that will eventually be ignored.

`Runtime/WarningPolicy.v` separates the registry and filter stages in
CPython 3.13.15 `Python/_warnings.c`. A registry probe is responsible
for invalidating entries when the filter version changes. Its line key
contains message text, category and line number. A hit short-circuits
the remaining policy. Filter lookup can call Python. A known, stable
filter list additionally determines the first matching action.

* `error` routes the constructed instance through the exception model.
* `ignore` returns without showing the warning.
* `always` displays without inserting the line key.
* `default`, `module` and `once` record the line key when a local registry
  is available. The latter two also check the two-item key of message
  and category. Without a local registry, `once` uses the global table
  and `module` goes straight to display.

The client in `examples/warnings` issues a default warning and immediately
takes the exception indicator. It returns NULL with a clear indicator
on success or transfers a strong reference to the error on failure.
Native regressions exercise the filter actions, version invalidation,
category and display-hook failures, source selection and UTF-8 errors.
