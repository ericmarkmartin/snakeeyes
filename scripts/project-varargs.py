"""Project a checked variadic call shape to a fixed Caesium import.

Native clients always use the unmodified Python declarations. Only the
front-end copy gets the generated declarations. Use arity selection for
one signature per argument count, or named regions for a symbol that
takes different types at the same arity.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys


# The native compiler checks each used fixed prefix against Python.h.
OBJ = "PyObject *"
TEXT = "const char *"
SIZE = "Py_ssize_t"
PREFIXES = {
    "PyTuple_Pack": (OBJ, SIZE),
    "Py_BuildValue": (OBJ, TEXT),
    "PyBytes_FromFormat": (OBJ, TEXT),
    "PyUnicode_FromFormat": (OBJ, TEXT),
    "PySys_Audit": ("int", TEXT, TEXT),
    "PySys_WriteStdout": ("void", TEXT),
    "PySys_WriteStderr": ("void", TEXT),
    "PySys_FormatStdout": ("void", TEXT),
    "PySys_FormatStderr": ("void", TEXT),
    "PyOS_snprintf": ("int", "char *", "size_t", TEXT),
    "PyErr_Format": (OBJ, OBJ, TEXT),
    "PyErr_WarnFormat": ("int", OBJ, SIZE, TEXT),
    "PyErr_ResourceWarning": ("int", OBJ, SIZE, TEXT),
    "PyObject_CallFunction": (OBJ, OBJ, TEXT),
    "PyObject_CallFunctionObjArgs": (OBJ, OBJ),
    "PyObject_CallMethod": (OBJ, OBJ, TEXT, TEXT),
    "PyObject_CallMethodObjArgs": (OBJ, OBJ, OBJ),
    "PyArg_Parse": ("int", OBJ, TEXT),
    "PyArg_ParseTuple": ("int", OBJ, TEXT),
    "PyArg_ParseTupleAndKeywords": ("int", OBJ, OBJ, TEXT, "char *const *"),
    "PyArg_UnpackTuple": ("int", OBJ, TEXT, SIZE, SIZE),
}

# Only types unchanged by the default argument promotions.
ALLOWED = {
    OBJ, TEXT, SIZE, "char *", "void *", "int", "unsigned int", "size_t",
    "long", "unsigned long", "long long", "unsigned long long",
    "PyObject **", "PyTypeObject *", "Py_buffer *", "int *", "long *",
    "unsigned char *", "short *", "unsigned short *", "unsigned int *",
    "unsigned long *", "long long *", "unsigned long long *",
    "Py_ssize_t *", "const char **", "char **", "void **", "wchar_t *", "const wchar_t *",
}
# The profile spelling avoids parentheses and commas inside a type.
# Both the native _Generic and the projected prototype see this exact type.
CONVERTER = "int (*)(PyObject *, void *)"
BUILDER = "PyObject *(*)(void *)"
MARK = "// snakeeyes-variadic "
INCLUDE = "#include <Python.h>"


def project(code):
    if code.count(INCLUDE) != 1:
        raise ValueError("expected exactly one Python.h include")
    checks, declarations, dispatches, shapes = [], [], [], {}
    lines = code.splitlines(keepends=True)
    header_line = code[:code.index(INCLUDE)].count("\n")
    for number, raw in enumerate(lines):
        line = raw.rstrip("\r\n")
        if MARK.strip() not in line:
            continue
        match = re.fullmatch(re.escape(MARK) + r"(Py\w+)\(([^()]*)\)(?: as ([a-z][a-z0-9_]*))?", line)
        if not match:
            raise ValueError(f"malformed variadic profile: {line}")
        symbol, groups, label = match.groups()
        if symbol not in PREFIXES:
            raise ValueError(f"unknown variadic symbol: {symbol}")
        result, *prefix = PREFIXES[symbol]
        extra = [ty.strip() for ty in groups.split(",")] if groups else []
        callbacks = {}
        if symbol in {"PyArg_Parse", "PyArg_ParseTuple", "PyArg_ParseTupleAndKeywords"}:
            callbacks["converter"] = CONVERTER
        if symbol in {"Py_BuildValue", "PyObject_CallFunction", "PyObject_CallMethod", "PySys_Audit"}:
            callbacks["builder"] = BUILDER
        if set(extra) - ALLOWED - callbacks.keys():
            raise ValueError(f"{symbol}: unsupported variadic types: {extra}")
        extra = [callbacks.get(ty, ty) for ty in extra]
        formals = [f"a{i}" for i in range(len(prefix) + len(extra))]
        params = ", ".join(formals)
        arity = len(formals)
        cases = shapes.setdefault(symbol, {})
        key = label if label is not None else arity
        if any(type(k) is not type(key) for k in cases):
            raise ValueError(f"{symbol}: choose named profiles or arity selection, not both")
        if key in cases:
            raise ValueError(f"repeated {symbol} profile {key}")
        profile = f"snakeeyes_va_{symbol}_{len(extra)}"
        if label is not None:
            if number <= header_line:
                raise ValueError("a named profile must follow the Python.h include")
            profile += "_" + label
            # Each marker selects the callee until the next marker for
            # this symbol. The native build sees only ordinary comments.
            lines[number] = f"#undef {symbol}\n#define {symbol}(...) {profile}(__VA_ARGS__)\n"
        cases[key] = profile
        checks.append(
            f"#ifdef {symbol}\n#error unexpected macro for {symbol}\n#endif\n"
            f"_Static_assert(_Generic(&{symbol}, {result} (*)({', '.join(prefix)}, ...): 1, "
            f'default: 0), "unexpected {symbol} signature");'
        )
        # _Generic is unevaluated. The original call evaluates each argument
        # once and is type-checked by the compiler as a real variadic call.
        typed = [
            f"(void)sizeof(char[_Generic(({v}), {ty}: 1, default: -1)])"
            for v, ty in zip(formals[len(prefix):], extra)
        ]
        typed.append(f"({symbol})({params})")
        checks.append(f"#define {profile}({params}) ({', '.join(typed)})")
        declarations.append(f"extern {result} {profile}({', '.join(prefix + extra)});")
    # All supported APIs take at least one fixed argument. A missing
    # profile selects an undeclared call and fails both C checks.
    for symbol, by_arity in shapes.items():
        if all(isinstance(key, str) for key in by_arity):
            continue
        highest = max(by_arity)
        selector = f"snakeeyes_select_{symbol}"
        slots = ", ".join(f"a{i}" for i in range(highest))
        choices = ", ".join(by_arity.get(i, "snakeeyes_unsupported_arity")
                            for i in range(highest, 0, -1))
        dispatch = (
            f"#define {selector}({slots}, choose, ...) choose\n"
            f"#define {symbol}(...) {selector}(__VA_ARGS__, {choices}, 0)(__VA_ARGS__)"
        )
        dispatches.append(dispatch)
    if not shapes:
        raise ValueError("missing variadic profiles")

    selected = "".join(lines)

    def inject(block):
        return selected.replace(INCLUDE, "\n".join([INCLUDE, *block]))

    return inject(checks + dispatches), inject(declarations + dispatches), inject(dispatches), shapes


# Use the host preprocessor on the original and projected client bodies.
# Keep the contents of literals intact when comparing tokens.
TOKEN = re.compile(r'''"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|\w+|[^\s]''')


def body(code, include):
    marker = "int snakeeyes_begin_checked_client;"
    expanded = subprocess.run(
        ["cc", "-std=c11", "-E", "-P", "-I", str(include), "-x", "c", "-"],
        input=code.replace(INCLUDE, INCLUDE + "\n" + marker),
        text=True, stdout=subprocess.PIPE, check=True,
    ).stdout
    _, client = expanded.split(marker)
    return TOKEN.findall(client)


CURSOR_FUNCTIONS = {
    "PyOS_vsnprintf", "PyArg_VaParse", "PyArg_VaParseTupleAndKeywords",
    "PyBytes_FromFormatV", "PyUnicode_FromFormatV", "PyErr_FormatV", "Py_VaBuildValue",
}


def check_cursors(code, include):
    # The opaque type is valid for an adjusted parameter only. Examine
    # the preprocessed body so a macro cannot hide a cursor operation.
    tokens = body(code, include)
    if tokens.count("va_list") != len(re.findall(r"\bva_list\b", code)):
        raise ValueError("unexpected va_list declaration after preprocessing")
    calls = "|".join(sorted(CURSOR_FUNCTIONS))
    direct = re.compile(
        rf", va_list (\w+) \) \{{ return (?:{calls}) \( ((?:\w+ , )+)\1 \) ; \}}"
    )
    # Only cursor-preserving APIs are eligible for the retry shape.
    # Both calls must read the very same parameter and format, with
    # no intervening operation on the caller's cursor.
    retry = re.compile(
        r", va_list (?P<cursor>\w+) \) \{ PyObject \* (?P<tmp>\w+) = "
        r"(?P<api>PyUnicode_FromFormatV|Py_VaBuildValue) "
        r"\( (?P<fmt>\w+) , (?P=cursor) \) ; if \( (?P=tmp) \) "
        r"\{ return (?P=tmp) ; \} PyErr_Clear \( \) ; "
        r"return (?P=api) \( (?P=fmt) , (?P=cursor) \) ; \}"
    )
    for i, token in enumerate(tokens):
        if token != "va_list":
            continue
        tail = " ".join(tokens[i - 1:])
        match = direct.match(tail)
        if match and match.group(1) not in match.group(2).split():
            continue
        match = retry.match(tail)
        if match and len({match["cursor"], match["fmt"], match["tmp"]}) == 3:
            continue
        raise ValueError("va_list must be a final parameter in a checked forward or retry")


def validate(code, include):
    if "va_list" in code:
        check_cursors(code, include)
    if MARK.strip() in code:
        native, fixed, fixed_body, shapes = project(code)
    else:
        native = fixed = fixed_body = code
        shapes = {}
    for text in (native, fixed):
        subprocess.run(
            ["cc", "-std=c11", "-fsyntax-only", "-Werror=implicit-function-declaration",
             "-Werror=incompatible-pointer-types", "-I", str(include), "-x", "c", "-"],
            input=text, text=True, check=True,
        )
    # Ignore the extra prototypes but require every projected import to
    # be used. An unexpected call shape must not select a different callee.
    original = body(code, include)
    actual = body(fixed_body, include)
    names = {name: sym for sym, shapes_for_name in shapes.items() for name in shapes_for_name.values()}
    if set(names) - set(actual) or set(shapes) & set(actual):
        raise ValueError("unused variadic profile or call outside checked projections")
    if [names.get(token, token) for token in actual] != original:
        raise ValueError("variadic projection changed the client body")
    return fixed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("include", type=Path)
    args = parser.parse_args()
    try:
        fixed = validate(args.source.read_text(), args.include)
    except ValueError as exc:
        sys.exit(str(exc))
    sys.stdout.write(fixed)


if __name__ == "__main__":
    main()
