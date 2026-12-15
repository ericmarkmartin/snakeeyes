"""Check the global assumptions of named SnakeEyes proofs after compilation."""

import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

# Fully qualified names keep the different client Proof.v files separate.
PROOF = re.compile(
    r"^\s*(?:(?:Local|Global)\s+)?"
    r"(?:Lemma|Theorem|Corollary|Proposition|Remark|Fact|Example)\s+([\w']+)",
)
CLOSED = "Closed under the global context"


def inventory(project):
    paths = {}
    files = []
    for line in project.read_text().splitlines():
        if line.startswith("-Q "):
            _, directory, name = line.split()
            paths[Path(directory)] = name
        elif line.endswith(".v") and not line.endswith("Code.v"):
            files.append(Path(line))

    proofs = {}
    for source in files:
        base = max((p for p in paths if p in source.parents), key=lambda p: len(p.parts))
        module = ".".join((paths[base], *source.relative_to(base).with_suffix("").parts))
        names, nested = [], []
        for line in source.read_text().splitlines():
            if match := re.match(r"^\s*Module\s+(\w+)\.", line):
                nested.append(match[1])
            elif nested and re.match(rf"^\s*End\s+{nested[-1]}\.", line):
                nested.pop()
            elif match := PROOF.match(line):
                names.append(".".join((*nested, match[1])))
        if names:
            proofs[module] = names
    return paths, proofs


def proof_tuple(names):
    # Rocq elaborates a comma-separated tuple as nested pairs. Keep
    # the depth logarithmic even when checking thousands of proofs.
    terms = ["@" + name for name in names]
    while len(terms) > 1:
        terms = [
            f"({terms[i]},\n{terms[i + 1]})" if i + 1 < len(terms) else terms[i]
            for i in range(0, len(terms), 2)
        ]
    return terms[0]


def main():
    paths, proofs = inventory(Path("_CoqProject"))
    options = [arg for path, logical in paths.items() for arg in ("-Q", str(path), logical)]
    names = [f"{module}.{name}" for module, group in proofs.items() for name in group]
    if not names:
        raise SystemExit("No proof declarations found")

    with TemporaryDirectory() as work:
        query = Path(work) / "CheckAssumptions.v"
        # Inspect the tuple once so Rocq traverses common dependencies once.
        # Print Assumptions follows the body of each referenced proof,
        # including opaque proofs closed with Qed.
        query.write_text(
            "".join(f"Require {module}.\n" for module in proofs)
            + "Definition named_proofs :=\n"
            + proof_tuple(names)
            + ".\nPrint Assumptions named_proofs.\n"
        )
        result = subprocess.run(
            ["rocq", "compile", "-q", *options, str(query)],
            stdout=subprocess.PIPE, text=True,
        )
        if result.returncode:
            print(result.stdout[-1000:])
            raise SystemExit(result.returncode)

    if result.stdout.strip() != CLOSED:
        raise SystemExit("Unexpected proof dependencies\n" + result.stdout)
    print(f"{len(names)} named proofs closed under the global context")


if __name__ == "__main__":
    main()
