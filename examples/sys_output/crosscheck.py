"""Compare the one-string format interpreter with both native formatters."""

import ctypes as c
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import random
import subprocess
import sysconfig
import tempfile


def inputs():
    raw = [
        b"", b"%", b"%.s", "🐍 café".encode(), b"\xed\xa0", b"\xed\xb0\x81",
        b"\xf0\x9f\x90", b"\xf4\x90\x80\x80", b"\xe0\xa0x", b"\xc0\xaf",
    ]
    rng = random.Random(813)
    raw.extend(bytes([b]) for b in range(1, 256))
    raw.extend(rng.randbytes(rng.randrange(1, 10)).replace(b"\0", b"X") for _ in range(384))
    for arg in raw:
        yield b"<%s>", arg
        limit = str(rng.randrange(len(arg) + 1)).encode()
        yield b"%%[%.00" + limit + b"s]%%", arg


def seq(values):
    return "[" + ";".join(map(str, values)) + "]"


def run(tmp):
    base = Path(__file__).resolve().parent
    library = tmp / "output.so"
    subprocess.run(["cc", "-std=c11", "-fPIC", "-shared", "-I", sysconfig.get_path("include"),
                    str(base / "sys_output.c"), "-o", str(library)], check=True)
    fmt = c.PyDLL(str(library)).client_format_stdout
    fmt.restype = None
    fmt.argtypes = (c.c_char_p, c.c_char_p)
    write = c.pythonapi.PyOS_snprintf
    write.argtypes = (c.c_void_p, c.c_size_t, c.c_char_p)
    target = c.create_string_buffer(128)
    cases = []
    for index, (pattern, arg) in enumerate(inputs()):
        with redirect_stdout(StringIO()) as stream:
            fmt(pattern, arg)
        text = stream.getvalue()
        status = write(target, len(target), pattern, c.c_char_p(arg))
        assert 0 <= status < len(target)
        cases.append(
            f"Example case{index} : run {seq(pattern)} {seq(arg)} = "
            f"Some ({seq(target.value)}, {seq(map(ord, text))}). Proof. vm_compute. reflexivity. Qed."
        )
    (tmp / "Cross.v").write_text(
        "From Stdlib Require Import List ZArith.\n"
        "From SnakeEyes.Runtime Require Import StringFormat.\n"
        "Import ListNotations. Local Open Scope Z_scope.\n"
        "Definition run fmt arg := option_map (fun pat => (bytes pat arg, unicode pat arg)) "
        "(parse fmt).\n" + "\n".join(cases) + "\n"
    )
    subprocess.run(["rocq", "compile", "-Q", str(base.parents[1] / "theories"), "SnakeEyes",
                    "Cross.v"], cwd=tmp, check=True)
    print(f"{len(cases)} pairs of formatting results checked")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp))
