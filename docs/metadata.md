# Interpreter metadata and path getters

The five narrow-string getters expose process-wide data. The build model
uses the revision, tag or branch, build date and time, compiler, release,
platform, copyright and free-threading configuration. It follows the
field widths of `Modules/getbuildinfo.c` and `Python/getversion.c` in
CPython 3.13.15. The version capacity lemma checks that even the longer
free-threaded form fits the static buffer. A getter returns the same
address on successive calls, with a read share for the caller.

The six wide-string path getters use a separate snapshot. An unset field
returns NULL without setting a Python exception. An explicit search path
takes precedence over a calculated one, including an explicitly empty
path. These deprecated functions remain in the 3.13 Limited API. The
snapshot can represent the initial empty configuration and later states.
No rule grants a permanent pointer across reconfiguration. Returning
the borrowed read share restores the configuration resource.

`examples/metadata` reads the version's first byte, compares the platform
through `PyOS_mystricmp`, and branches on the prefix pointer before reading
its first word. The native checks also link a fresh embedded executable to
observe getters before interpreter initialization. The Python checks read
the initialized configuration and confirm that appending to `sys.path`
does not update the stored search path.
