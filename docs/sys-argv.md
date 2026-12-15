# Legacy argument-vector setters

Both setters accept an array of pointers to NUL-terminated wide strings.
The Linux binding checks signed 32-bit `wchar_t` and lends a fraction of
the pointer array as well as each string. The client recovers all these
shares on return. A null array or nonpositive count needs no storage.
Both cases initialize `sys.argv` to a list containing one empty string.

In CPython 3.13.15 `Python/sysmodule.c` lines 4023–4100 build the argument
list, assign it to `sys.argv` and release the temporary. The `ready` lemma
identifies the exact strings at construction. The assignment and release
can run callbacks. They precede any filesystem observations or path
lookup, so the resulting world can differ from the construction world.

`PySys_SetArgvEx` updates the search path for any nonzero update flag.
`PySys_SetArgv` consults the isolation flag at entry. The generated
`client_reset` proof uses null storage, zero count and no path update.

## Search path computation

The executable `path0` follows the POSIX branch of
`_PyPathConfig_ComputeSysPath0` in `Python/pathconfig.c`. Filesystem
observations supply the outcomes of the native wide-character operations
within their platform limits.

* `-c` and an empty first argument select the empty string.
* `-m` uses the current directory. An unavailable directory skips
  insertion altogether.
* For scripts the algorithm handles an initial symbolic link, then tries
  to resolve the resulting path. If that fails, the unresolved spelling
  still supplies its directory. For example, a missing `sub/file.py` can
  select `sub`.

A missing `sys.path` skips insertion. For a list the new entry goes at
index zero. This happens through list storage even for a subclass.

## Fatal exits

The setters return void. An error creating or installing the argument
list, constructing the path entry, looking up the path or inserting
into it calls `Py_FatalError`. The runtime relation records the failed
stage and exception. The client rule's `returning` premise rules out all
such exits, including allocation failure. The contract does not prove
that allocation always succeeds.

Native checks include negative counts, null vectors, surrogates,
symlinks, missing paths, a deleted working directory and startup with
`-I`. A separate child with core dumps disabled checks the fatal
diagnostic for a non-list path.
