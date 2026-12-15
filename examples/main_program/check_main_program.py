"""Exercise each program entry from a fresh, uninitialized process."""

from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

library = Path(sys.argv[1]).resolve()


def config(*args):
    return shlex.split(subprocess.check_output(["python3-config", *args], text=True))


def run(driver, kind, args, expected, ran=True):
    proc = subprocess.run([driver, kind, "python3", *args], stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=30, check=True)
    report = f"driver returned {expected} {int(ran)}\n".encode()
    assert proc.stdout.endswith(report), (proc.stdout, proc.stderr, args)
    return proc


with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "main"
    subprocess.run(["cc", "-std=c11", *config("--includes"),
                    str(Path(__file__).with_name("embed.c")), str(library),
                    *config("--embed", "--ldflags"), "-o", path], check=True)
    for mode in ("wide", "bytes"):
        version = run(path, mode, ["--version"], 0, ran=False)
        assert b"Python 3.13" in version.stdout
        assert b"usage:" in run(path, mode, ["-h"], 0, ran=False).stdout
        run(path, mode, ["-c"], 2, ran=False)
        run(path, mode, ["-m"], 2, ran=False)
        run(path, mode, ["--invalid-option"], 2, ran=False)
        run(path, mode, ["-c", "raise SystemExit(37)"], 37)
        run(path, mode, ["-c", "raise SystemExit(-5)"], -5)
        run(path, mode, ["-c", "raise RuntimeError('test')"], 1)
        run(path, mode, ["-c", "import sys; assert sys.argv == ['-c', '-m', 'x']", "-m", "x"], 0)
        run(path, mode, ["-c", "import sys\nclass Bad:\n def flush(self): raise OSError\n"
                         "sys.stdout = Bad()\nsys.stderr = None\nraise SystemExit(37)"], 120)
        run(path, mode, ["-I", "-S", "-c", "pass"], 0)
        run(path, mode, ["-"], 0)
        run(path, mode, [], 0)
    run(path, "bytes", ["-c", "import sys; assert sys.argv[1] == chr(0x1f40d)", "🐍"], 0)
