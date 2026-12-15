# Frozen imports

`PyImport_ImportFrozenModuleObject` and `PyImport_ImportFrozenModule`
return 1 after successful initialization, 0 for a miss, and -1 with a
pending error on failure. The object entry treats a null pointer, Python
`None`, and a failed UTF-8 conversion as a miss, including an embedded
NUL or isolated surrogate. The byte entry interns its UTF-8 name first
and propagates a decoding failure.

The pure catalog uses CPython 3.13.15's lookup order in `Python/import.c`.
Bootstrap entries take precedence over custom entries. Enabled standard
and test entries come last. A custom exclusion stops the search. A
zero-length image or an initial zero byte is invalid. The binding supplies
normalized readable image bytes and the legacy size sign, which can mark
a package. Alias metadata determines the original name.

The model treats unmarshalling as an effect and checks that the returned
object is code. It distinguishes a failed decode from an object of the
wrong type. Package setup installs an empty `__path__`, then the shared
[module execution](import-execution.md) operations prepare a dictionary
and run the code. The temporary module result is released before writing
`__origname__`. A failure at that last write can follow successful execution.

## Scope of the returning contract

The binding must establish that any code reached by this call is suitable
for module execution. The `safe` precondition additionally excludes two
package preparation failures in the pinned implementation. This restriction
comes from a source inspection of reference ownership.

* `Objects/moduleobject.c:553–559` returns a borrowed dictionary from
  `PyModule_GetDict`.
* `Python/import.c:3084` places that borrow in `d`. Failure to allocate the
  empty list or to install `__path__` jumps to `err_return` before the
  strong dictionary acquisition at line 3096.
* `Python/import.c:3125–3127` decrements `d` on the common error path.
  The two earlier jumps appear to release a reference the function did
  not acquire.

`package_safe` quantifies over the reachable module and dictionary at
that point. It leaves ordinary package-lookup failures, nonpackage imports,
and later execution failures available. No fault injection was performed
on the two questionable exits. Native tests use successful package setup.

## Client

`wp_load` proves the generated branch on equality with 1. Only a successful
initialization calls `PyImport_GetModule`. That second lookup can still
miss or fail, and a successful object result carries a strong reference.
Native checks run with `-X frozen_modules=on` and `off` in fresh processes,
cover aliases, package initialization, invalid names, and a missing module.
