"""The pre-initialization setters run only in a fresh process."""

from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

library = Path(sys.argv[1]).resolve()
flags = subprocess.check_output(["python3-config", "--embed", "--ldflags"], text=True)
with tempfile.TemporaryDirectory() as tmp:
    driver = Path(tmp) / "preinit"
    subprocess.run(["cc", "-std=c11", str(Path(__file__).with_name("preinit.c")),
                    str(library), *shlex.split(flags), "-o", str(driver)], check=True)
    subprocess.run([str(driver)], check=True)
