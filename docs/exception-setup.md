# Exception classes and import errors

The four contracts in `ExceptionSetup.v` follow CPython 3.13.15
`Python/errors.c`. A class constructor starts with a clear indicator and
returns either a strong reference or a pending exception. Names and docs
are NUL-terminated UTF-8 inputs with caller-owned read shares. Supplied
namespace objects must be dictionaries. The argument handles stay live,
but their objects can change.

`PyErr_NewException` splits the name at the last dot. Missing dots are
errors. If the dictionary already contains `__module__`, CPython skips
decoding the prefix. A tuple base is passed through, a single base is
wrapped, and a missing base means `Exception`. The class creation step
includes the metaclass call and its effects. A custom metaclass can even
return an unrelated object. With both base and dictionary omitted,
`wp_default` proves that success supplies a valid exception class derived
from `Exception`.

`PyErr_NewExceptionWithDoc` obtains a dictionary and writes any supplied
docstring before checking the name. The update to a supplied dictionary
can survive an unqualified-name error. The native tests exercise that
ordering, invalid UTF-8 and a metaclass returning an integer.

`PyErr_SetImportErrorSubclass` checks the class before looking for a
message. It passes one positional message and the three keywords
`name`, `path` and `name_from`, defaulting missing values to Python
`None`. The constructor may raise or return a different exception. Its
result's actual type drives normalization. `PyErr_SetImportError` selects
the built-in class. With a direct type check, `builtin_import` proves
either a construction failure or installation of the precise instance
constructed with those fields. It records the fields before chaining and
temporary cleanup, both of which can affect the world.

The shared `Runtime/Raise.v` handles sequencing, normalization and
temporary release for calls that always set an error. The Iris protocol
separates the required inputs from what the caller gets back. Its Caesium
binding checks for a null return. In `examples/exception_setup`,
`client_capture` immediately calls `PyErr_GetRaisedException` and returns
the resulting strong reference with a clear indicator, including when
constructing the requested error itself failed.
