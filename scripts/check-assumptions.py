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
        # Scan the entire project. Generated sources normally contain only
        # definitions, and hand-written modules can also end in Code.v.
        elif line.endswith(".v"):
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


# RefinedC emits one definition per translated client function. Match the
# inventory used by coverage.py before asking Rocq about actual dependencies.
WRAPPER = r"impl_client_\w+"
PRINTED = re.compile(rf"^((?:\w+\.)+{WRAPPER})\s*:", re.M)


def client_wrappers(paths):
    wrappers = []
    for directory, logical in paths.items():
        if directory.parent != Path("examples"):
            continue
        source = (directory / "Code.v").read_text()
        generated = set(re.findall(rf"^\s*Definition ({WRAPPER})\b", source, re.M))
        references = set(re.findall(rf"\b{WRAPPER}\b", (directory / "Proof.v").read_text()))
        if not generated or generated != references:
            raise SystemExit(f"{directory}: generated/proof mismatch {sorted(generated ^ references)}")
        wrappers.extend(f"{logical}.Code.{name}" for name in sorted(generated))
    return wrappers


def main():
    paths, proofs = inventory(Path("_CoqProject"))
    options = [arg for path, logical in paths.items() for arg in ("-Q", str(path), logical)]
    names = [f"{module}.{name}" for module, group in proofs.items() for name in group]
    if not names:
        raise SystemExit("No proof declarations found")
    wrappers = client_wrappers(paths)
    clients = [f"{module}.{name}" for module, group in proofs.items()
               if module.startswith("SnakeEyes.Examples.") and module.endswith(".Proof")
               for name in group]
    if wrappers and not clients:
        raise SystemExit("No client proof declarations found")

    with TemporaryDirectory() as work:
        query = Path(work) / "CheckAssumptions.v"
        # Inspect the tuple once so Rocq traverses common dependencies once.
        # Both commands follow proof bodies, including opaque proofs closed
        # with Qed. Only Proof.v modules contribute roots to the client check.
        commands = (
            "".join(f"Require {module}.\n" for module in proofs)
            + "Definition named_proofs :=\n" + proof_tuple(names)
            + '.\nRedirect "closed" Print Assumptions named_proofs.\n'
        )
        if wrappers:
            # Check uses the same shortest unambiguous names as Print, even
            # when several different examples define e.g. impl_client_get.
            commands += (
                "Definition client_proofs :=\n" + proof_tuple(clients)
                + '.\nRedirect "used" Print All Dependencies client_proofs.\n'
                + "".join(f"Check @{name}.\n" for name in wrappers)
            )
        query.write_text(commands)
        result = subprocess.run(
            ["rocq", "compile", "-q", "-output-directory", work, *options, str(query)],
            stdout=subprocess.PIPE, text=True,
        )
        if result.returncode:
            print(result.stdout[-1000:])
            raise SystemExit(result.returncode)
        closed = (Path(work) / "closed.out").read_text().strip()
        if closed != CLOSED:
            raise SystemExit("Unexpected proof dependencies\n" + closed)
        print(f"{len(names)} named proofs closed under the global context")
        if wrappers:
            labels = PRINTED.findall(result.stdout)
            if len(labels) != len(wrappers) or len(set(labels)) != len(wrappers):
                raise SystemExit("Could not identify every translated client in Rocq's output")
            used = set(PRINTED.findall((Path(work) / "used.out").read_text()))
            missing = [name for label, name in zip(labels, wrappers) if label not in used]
            if missing:
                raise SystemExit("No named client proof depends on\n" + "\n".join(missing))
            print(f"{len(wrappers)} generated client bodies in named proof dependencies")


if __name__ == "__main__":
    main()
