"""Regression checks for the limited, fixed-shape variadic projection."""
from pathlib import Path
import runpy
import subprocess
import sys
import sysconfig
import tempfile


projector = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("project-varargs.py")
config = runpy.run_path(str(projector))
include = sysconfig.get_path("include")
header = "#define Py_LIMITED_API 0x030D0000\n#include <Python.h>\n"
mark = config["MARK"]


def check(text, valid=True):
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "input.c"
        path.write_text(header + text)
        result = subprocess.run(
            [sys.executable, str(projector), path, include],
            capture_output=True, text=True,
        )
    if valid and result.returncode != 0:
        raise AssertionError(result.stderr)
    if not valid and result.returncode == 0:
        raise AssertionError(f"accepted invalid profile:\n{text}")
    return result.stdout


# Check every prefix against the pinned Python.h. These are type probes
# only. The placeholder arguments are deliberately never executed.
samples = []
for symbol, (_, *prefix) in config["PREFIXES"].items():
    args = ", ".join(f"({ty})0" for ty in [*prefix, "PyObject *"])
    samples.append(f"{mark}{symbol}(PyObject *)\nvoid sample_{symbol}(void) {{ {symbol}({args}); }}\n")
check("\n".join(samples))

both = f"""{mark}PyTuple_Pack()
{mark}PyTuple_Pack(PyObject *, PyObject *)
PyObject *pair(PyObject *x) {{ return PyTuple_Pack(2, x, x); }}
PyObject *zero(void) {{ return PyTuple_Pack(0); }}
"""
generated = check(both)
assert "snakeeyes_va_PyTuple_Pack_0" in generated
assert "snakeeyes_va_PyTuple_Pack_2" in generated
check(both.replace("2, x, x", "2, x, 1"), False)
check(both.replace("2, x, x", "1, x"), False)
check(both.replace("2, x, x", "3, x, x, x"), False)
check(both.replace("2, x, x", "2, x, (void *)x"), False)
check(both.replace("PyTuple_Pack(0)", "(PyTuple_Pack)(0)"), False)
check(both + f"{mark}PyTuple_Pack(int, int)\n", False)
check(both + f"{mark}PyTuple_Pack(short)\n", False)
check(both + f"{mark}PyTuple_Pack(int)\n", False)
check(both + f"{mark}PyNotInTheManifest(void *)\n", False)
converter = f"""{mark}PyArg_ParseTuple(converter, void *)
typedef int (*convert)(PyObject *, void *);
int parse(PyObject *args, convert fun, void *ctx)
{{ return PyArg_ParseTuple(args, "O&", fun, ctx); }}
"""
assert config["CONVERTER"] in check(converter)
check(converter.replace("typedef int", "typedef long"), False)
check(converter.replace("void *);", "PyObject **);"), False)
check(converter.replace("void *ctx", "PyObject **ctx"), False)
check(converter.replace("PyArg_ParseTuple", "Py_BuildValue"), False)
regions = f"""{mark}Py_BuildValue(long) as native_long
PyObject *wide(const char *fmt, long x) {{ return Py_BuildValue(fmt, x); }}
{mark}Py_BuildValue(long long) as wider
PyObject *wider(const char *fmt, long long x) {{ return Py_BuildValue(fmt, x); }}
"""
projected = check(regions)
for name in ("native_long", "wider"):
    assert f"snakeeyes_va_Py_BuildValue_1_{name}" in projected
check(regions.replace("long long x", "long x"), False)
check(regions.replace("as wider", "as native_long"), False)
check(regions.replace(" as native_long", ""), False)
check(regions.replace("Py_BuildValue(fmt, x)", "(Py_BuildValue)(fmt, x)", 1), False)
check(regions + f"{mark}Py_BuildValue(int) as unused\n", False)
check("void before(void) { Py_BuildValue(\"\"); }\n" + regions, False)
builder = f"""{mark}Py_BuildValue(builder, void *)
typedef PyObject *(*make)(void *);
PyObject *invoke(const char *fmt, make fn, void *ctx)
{{ return Py_BuildValue(fmt, fn, ctx); }}
"""
assert config["BUILDER"] in check(builder)
check(builder.replace("typedef PyObject *", "typedef int"), False)
check(builder.replace("void *);", "PyObject *);"), False)
check(builder.replace("builder,", "converter,"), False)
scalar = f"""{mark}PyArg_ParseTuple(unsigned char *, short *, unsigned long long *)
int parse(PyObject *args, unsigned char *a, short *b, unsigned long long *c)
{{ return PyArg_ParseTuple(args, "bhK", a, b, c); }}
"""
check(scalar)
check(scalar.replace("unsigned char *a", "char *a"), False)
check(scalar.replace("short *b", "unsigned short *b"), False)
# long and long long have the same width here but remain distinct types.
check(scalar.replace("unsigned long long *c", "unsigned long *c"), False)
views = f"""{mark}PyArg_ParseTuple(Py_buffer *, char **, void **)
int parse(PyObject *args, Py_buffer *a, Py_buffer *b, Py_buffer *c)
{{ return PyArg_ParseTuple(args, "s*y*w*", a, (char **)b, (void **)c); }}
"""
check(views)
check(views.replace("(void **)c", "c"), False)
check(views.replace("(char **)b", "(void **)b"), False)
cursor = """
PyObject *client_v(const char *fmt, va_list values)
{
    return Py_VaBuildValue(fmt, values);
}
"""
assert check(cursor) == header + cursor
check(both + cursor)
check(cursor.replace("return", "va_end(values); return"), False)
check(cursor.replace("return", "va_list copy; va_copy(copy, values); return"), False)
check(cursor.replace("return", "(void)sizeof *values; return"), False)
check(cursor.replace("return", "HIDE(values); return").replace(
    "PyObject *client_v", "#define HIDE(a) va_end(a)\nPyObject *client_v"), False)
check(cursor.replace("fmt, values", "fmt, 0"), False)
check(cursor.replace("fmt, values", "values, values"), False)
check(cursor.replace("Py_VaBuildValue", "Py_BuildValue"), False)
check(cursor + "va_list saved;\n", False)
retry = """
PyObject *client_retry(const char *fmt, va_list values)
{
    PyObject *item = PyUnicode_FromFormatV(fmt, values);
    if (item) { return item; }
    PyErr_Clear();
    return PyUnicode_FromFormatV(fmt, values);
}
"""
assert check(retry) == header + retry
check(cursor + retry)
check(retry.replace("PyUnicode_FromFormatV", "Py_VaBuildValue"))
check(retry.replace("PyUnicode_FromFormatV", "PyBytes_FromFormatV"), False)
check(retry.replace("PyUnicode_FromFormatV", "Py_VaBuildValue", 1), False)
check(retry.replace("PyErr_Clear();", "va_end(values); PyErr_Clear();"), False)
check(retry.replace("return PyUnicode_FromFormatV(fmt,", "return PyUnicode_FromFormatV(item,"), False)
check(retry.replace("fmt, values", "values, values"), False)
check(retry.replace("if (item)", "if (!item)"), False)
check(retry.replace("fmt, values", "fmt, 0", 1), False)
print(f"checked {len(samples)} variadic prefixes, named and multi-arity projections, va_list forwarding")
