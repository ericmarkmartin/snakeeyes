# Absolute and relative imports

`PyImport_ImportModuleLevelObject` operates directly on a Python name.
`PyImport_ImportModuleLevel` first decodes a UTF-8 C string, then drops
that temporary after the object call. The rules assume an initialized
interpreter with a modules mapping, an attached thread, a clear error
indicator and normal import tracing settings. Both return a strong
reference on success. They preserve the caller's arguments. CPython
accepts the locals parameter but never inspects it in these operations.

## Deciding the absolute name

`Runtime/RelativeNames.v` follows `resolve_name` in CPython 3.13.15
`Python/import.c`. Level zero requires a nonempty string. A positive
level needs a globals dictionary. The resolver consults `__package__`
and `__spec__`. When both supply information it checks equality against
`__spec__.parent` and warns on a mismatch. If neither is available it
warns before reading `__name__`. Membership of `__path__` determines
whether to keep the full fallback name. Its value can be false.
Attribute access, equality, dictionary operations, warnings and temporary
reference releases can all change the world.

The executable `parent` and `ascend` functions implement package ascent,
including an empty name and attempts to go above the root. `parent_prefix`
proves that the removed suffix has no dot. The corresponding
`first_prefix` lemma proves the prefix used by an absolute dotted import
has no further dot, so its recursive import needs just one extra call.

## Loading and selecting

The initial cache lookup, initialization check and second lookup share
the operations of [the module cache](import-cache.md). A miss, a stored
Python `None`, or a replacement during initialization leads to the import
audit and `_find_and_load` callbacks. A loader failure propagates.
The callback effects abstract gathering system search paths, auditing
and executing importlib. They do not guarantee that a successful result
is a module or that it remains in the cache.

Only after loading does the implementation test the fromlist. A truthy
fromlist on an object with `__path__` calls `_handle_fromlist`. Without a
truthy fromlist an undotted import returns the loaded object. A dotted
absolute import imports the first component again. A dotted relative
import looks up the qualified prefix in the cache and raises on a miss.
The model releases the absolute name before the loaded object, then
trims importlib frames on failure.

The generated `client_top` proof specializes the object API to zero level
and three null arguments. Given a nonempty undotted string, its successful
result is precisely the strong reference selected by `obtain`, with both
temporary releases accounted for. Native tests exercise name resolution,
warnings as errors, missing prefixes, re-entry through a `__spec__`
property, and observable audit, loader and fromlist callbacks.
