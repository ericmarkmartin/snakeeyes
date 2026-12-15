# Setting the program name and Python home

`Py_SetProgramName` and `Py_SetPythonHome` are deprecated Limited API
entry points for configuring an embedded interpreter. Their contracts
use the same `Metadata.paths` as the [path getters](metadata.md). Each
updates one field, preserving the other paths. The most recent setting
wins, including replacement with the same input. The pinned 3.13.15
bodies in `Python/pathconfig.c:255–295` clear the field on either a null
pointer or an empty string.

## Storage and failure

For portable callers the API documentation requests an immutable
wide string with static lifetime. This binding targets the pinned
implementation, where a borrowed, independently live terminated string
suffices for the duration of the call. The binding requires 32-bit
signed `wchar_t`. Its borrowed fraction is returned unchanged.

Both setters release the old private buffer **before** duplicating
the new nonempty input with the default raw allocator. Passing a
getter's current pointer back to the setter can therefore invalidate
the source during the call. `CAPI.Preconfiguration.protected` holds
the two private strings exclusively. A frame supplied by the runtime
tracks the pointer fields, raw deallocation obligations and other path
state. `input_independent` derives nonoverlap of every source byte with
each of the owned ranges, including interior aliases. The caller must
also return outstanding getter loans to recover the configuration.

If duplication fails, `path_out_of_memory` invokes a fatal error after
clearing the field. The pure `attempt` relation distinguishes this from
a normal return. The returning Iris contract consumes a `duplicate`
reservation for each nonempty input. Clearing requires no allocation.
A separate permission for the pre-initialization phase is returned on
every normal exit. Startup can require this permission and the resulting
configuration together.

## Reading the result

The copy clients configure a field and query it. `wp_distinct` proves
that, given full ownership of a nonempty source, the returned storage
is disjoint from it. It returns the read loan and restores the configuration
for further calls. The pair clients either replace the program name or
set the home after the name. Their postconditions expose the final name
through the existing path getter protocol.

The shared library is exercised by a fresh process in `preinit.c` to
avoid modifying the Python driver. The standalone test in `embed.c`
passes a configured program name through startup, finalization and
reinitialization, querying the current pointer each time. The ordinary
`Py_FinalizeEx` path retains global path settings for subsequent use.
`pymain_free` in `Modules/main.c:776–786` explicitly clears them on
the main-program path. The default-field rule in this model covers
`_PyPathConfig_ReadGlobal`, where an explicit `PyConfig` value takes
priority over a preconfigured default.
