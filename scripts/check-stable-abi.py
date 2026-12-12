"""Check Python imports in the Linux example libraries against CPython's manifest."""
import subprocess
import sys
import tomllib
from pathlib import Path


def python_imports(library):
    output = subprocess.check_output(
        ["nm", "--dynamic", "--undefined-only", "--format=posix", library],
        text=True,
    )
    for line in output.splitlines():
        symbol = line.split()[0].split("@")[0]
        if symbol.startswith(("Py", "_Py")):
            yield symbol


manifest = tomllib.loads(Path(sys.argv[1]).read_text())
# Macro expansions may import ABI-only symbols. Source visibility is checked
# separately by compiling the clients against the Limited API headers.
stable = manifest["function"].keys() | manifest["data"].keys()
failures = []
for library in sys.argv[2:]:
    unexpected = set(python_imports(library)) - stable
    if unexpected:
        failures.append(f"{library} imports unlisted symbols {sorted(unexpected)}")
if failures:
    sys.exit("\n".join(failures))
