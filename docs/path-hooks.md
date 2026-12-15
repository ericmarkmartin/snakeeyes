# Importing a path entry

`PyImport_GetImporter` assumes an initialized interpreter and a clear
exception indicator. The contract returns a strong reference on every
success. Python `None` means that the path has no finder. A null C pointer
reports an exception. The `cached` lemma and its Iris and Caesium versions
give the exact result for a stable lookup, including a negative entry.

In CPython 3.13.15, `Python/import.c` lines 3322–3394 first retain the
interpreter's `sys.path_importer_cache` and `sys.path_hooks`, then require
a list of hooks and a dictionary cache even for a hit. The model uses the
dictionary storage and list element operations directly. The original
hook count bounds the loop, but each element comes from the current list.
Appending a hook does not extend the search. Replacing a later hook takes
effect immediately and shortening the list can raise `IndexError`.

A miss installs `None` before calling any hook, so a recursive lookup
can observe the provisional entry. An `ImportError` or subclass is cleared
and the search continues. A different exception aborts the search.
Exhaustion returns `None`. Neither exit restores the cache after a hook
changes it. A successful hook result is stored, with an explicit release
of the temporary reference if the final dictionary write raises.

The generated clients prove a negative hit returns an owned reference
and show how to prime the cache using `Py_DecRef` followed by
`PyErr_Occurred`. The native checks exercise re-entry, cache and list
mutation, malformed system attributes, and a path whose hash raises on
the final write. A weak reference checks the temporary finder's lifetime.
