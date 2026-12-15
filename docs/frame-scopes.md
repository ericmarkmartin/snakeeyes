# Frame reflection and locals

The seven `PyEval_Get*` frame and namespace operations use the 3.13 Limited
API in an initialized interpreter with an attached thread state. A logical
activation and its lazily materialized frame object have different identities.
Only the current complete interpreter frame is observed. The object, when
available, carries the same code, line and instruction view as the
[traceback rules](traceback.md).

| Query | Active frame | No active frame |
| --- | --- | --- |
| `PyEval_GetBuiltins` and `PyEval_GetFrameBuiltins` | Frame builtins | Interpreter builtins |
| `PyEval_GetGlobals` and `PyEval_GetFrameGlobals` | Frame globals | Null, indicator unchanged |
| `PyEval_GetLocals` and `PyEval_GetFrameLocals` | Mapping or proxy-derived dictionary | Null, attempts to raise `SystemError` |
| `PyEval_GetFrame` | Borrowed frame, or null on failed materialization | Null |

For the first three pairs, the first result is borrowed and the second
owned. Globals and builtins preserve the pending exception. Frame and locals
rules start with a clear indicator. CPython clears a materialization failure
in `PyEval_GetFrame` and propagates it when building a locals proxy.
`already_visible` rules out that failure if the object is already present.

## Locals

The model follows `Python/ceval.c` and `Objects/frameobject.c` in CPython
3.13.15. A plain unoptimized scope with no hidden locals returns its actual
mapping, creating one when missing. An optimized scope or one with hidden
locals exposes a proxy. An explicitly supplied mapping can itself be a
proxy, so the second decision inspects the returned mapping.

With a proxy, `PyEval_GetFrameLocals` builds a new dictionary while
`PyEval_GetLocals` updates the frame's shared cache in place. Both use the
existing dictionary merge relation for `PyDict_Update`, including callback
effects. The update can retain keys absent from the proxy, such as a deleted
local or a key supplied by a client. On failure the partially updated cache
stays installed. The owned path drops its temporary dictionary. Both paths
release the proxy. The model leaves allocation, callback and finalizer
effects to the runtime binding. The `cache_hit` lemma identifies the exact
merge target and accounts for proxy release on both exits.

## Clients and checks

`wp_hold_globals` proves that a borrowed lookup followed by `Py_XNewRef`
implements the contract for the strong lookup, even with a pre-existing
exception. `wp_current_code` follows the generated pointer test, uses a
scoped frame loan to call `PyFrame_GetCode`, and returns a strong reference
or a clean null. `wp_known_code` gives the exact code and unchanged world
when the visible frame is already known.

The native tests exercise optimized code, a shared cache containing deleted
locals, custom globals and builtins, and an explicit locals mapping. The
adapter promotes borrowed references before handing them to ctypes.
`examples/frame_scopes/embed.c` embeds a fresh interpreter and checks all
three different no-frame outcomes before finalization.
