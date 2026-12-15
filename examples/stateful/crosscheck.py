"""Check the Rocq parser against CPython through the generated clients' C source."""
import ctypes as c
from pathlib import Path
import random
import subprocess
import sysconfig
import tempfile


def samples(codec, rng):
    chunks = set()
    for sample in ["", "a\0b", "a🐍", "é⚙️", "𝄞AB", "þ", "\u2028", "¡", "A+B"]:
        encoded = sample.encode("utf-" + codec)
        chunks.update(encoded[:n] for n in range(len(encoded) + 1))
    if codec == "7":
        chunks.update([b"+A", b"+-+", b"+A!A", b"+AOk!", b"+A\xff", b"+2AA-",
                       b"+2AA", b"+2AAa-", b"+3AA-"])
    if codec == "8":
        chunks.update([b"\xed\xa1", b"\xf0\x80", b"\xff", b"\xe0\xa0", b"\xed\xa0\x80",
                       b"\xed\xb0", b"\xc1"])
    for _ in range(24):
        chunks.add(rng.randbytes(rng.randint(1, 8)))
    for chunk in sorted(chunks):
        for partial in [True, False]:
            explicit = codec in ["16", "32"] and rng.randint(1, 3) == 1
            yield chunk, partial, rng.choice([0, 1, -1]) if explicit else 0


def data(xs):
    return "[" + ";".join(map(str, xs)) + "]"


def check_case(lib, index, codec, raw, partial, order):
    fn = getattr(lib, "client_utf" + codec)
    fn.restype = c.py_object
    bo = c.c_int(order)
    count = c.c_ssize_t(-1)
    args = [c.byref(bo)] if codec in ["16", "32"] else []
    try:
        value = fn(c.c_char_p(raw), c.c_ssize_t(len(raw)), None, *args,
                   c.byref(count) if partial else None)
        if partial:
            assert 0 <= count.value <= len(raw)
        remaining = raw[count.value:] if partial else b""
        expected = f"Some ({data(map(ord, value))}, {data(remaining)})"
    except UnicodeDecodeError:
        assert count.value == -1
        expected = "None"
    names = {0: "Native", 1: "Big", -1: "Little"}
    return (
        f"Example case{index} : parse U{codec} {names[order]} {str(partial).lower()} "
        f"{data(raw)} = {expected} /\\ effective U{codec} {names[order]} "
        f"{data(raw)} = {names[bo.value]}. Proof. split; vm_compute; reflexivity. Qed."
    )


def run(tmp):
    source = Path(__file__).resolve().parent
    theories = source.parents[1] / "theories"
    library = tmp / "stateful.so"
    subprocess.run(["cc", "-std=c11", "-fPIC", "-shared", "-I", sysconfig.get_path("include"),
                    str(source / "stateful.c"), "-o", str(library)], check=True)
    lib = c.PyDLL(str(library))
    rng = random.Random(7222)
    cases = []
    for codec in ["7", "8", "16", "32"]:
        for args in samples(codec, rng):
            cases.append(check_case(lib, len(cases), codec, *args))
    (tmp / "Cross.v").write_text(
        "From Stdlib Require Import List ZArith.\n"
        "From SnakeEyes.Runtime Require Import StatefulDecode.\n"
        "Import ListNotations. Local Open Scope Z_scope.\n" +
        "\n".join(cases) + "\n"
    )
    subprocess.run(["rocq", "compile", "-Q", str(theories), "SnakeEyes", "Cross.v"],
                   cwd=tmp, check=True)
    print(f"{len(cases)} parser comparisons passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp))
