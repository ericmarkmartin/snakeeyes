"""Observe terminal events only in isolated helper processes."""

from pathlib import Path
import shlex
import signal
import subprocess
import sys
import tempfile

library = Path(sys.argv[1]).resolve()


def config(*args):
    return shlex.split(subprocess.check_output(["python3-config", *args], text=True))


with tempfile.TemporaryDirectory() as directory:
    driver = Path(directory) / "terminate"
    subprocess.run(["cc", "-std=c11", *config("--includes"),
                    str(Path(__file__).with_name("embed.c")), str(library),
                    *config("--embed", "--ldflags"), "-o", driver], check=True)

    def run(*args):
        return subprocess.run([driver, *args], cwd=directory, capture_output=True, timeout=30)

    marker = b"registered cleanup ran\n"
    for arg, expected, clean in (("inactive", 23, False), ("active", 23, True), ("flush", 120, True)):
        child = run(arg)
        assert child.returncode == expected, (child.returncode, child.stderr)
        assert child.stderr.count(marker) == int(clean), child.stderr

    # The helper disables core files before it calls Py_FatalError.
    child = run("fatal")
    assert child.returncode == -signal.SIGABRT, (child.returncode, child.stderr)
    assert b"intentional termination test" in child.stderr and marker not in child.stderr
