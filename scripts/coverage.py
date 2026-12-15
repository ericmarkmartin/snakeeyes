"""Inventory Limited API spellings used in the project's C client wrappers."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sysconfig
import tomllib


def target_functions(manifest):
    # Use the same header configuration as the native clients.
    macros = subprocess.check_output(
        ["cc", "-std=c11", "-dM", "-E", "-x", "c", "-DPy_LIMITED_API=0x030D0000",
         "-I", sysconfig.get_path("include"), "-include", "Python.h", "-"],
        input="", text=True,
    )
    defined = set(re.findall(r"^#define (\w+)", macros, re.M))
    return {name for name, entry in tomllib.loads(manifest.read_text())["function"].items()
            if not entry.get("abi_only") and ("ifdef" not in entry or entry["ifdef"] in defined)}


def client_calls(directory):
    # Inspect source before macro expansion to retain aliases. Only client_*
    # bodies count, excluding registration routines and native test adapters.
    source = directory / f"{directory.name}.c"
    proof = directory / "Proof.v"
    code = re.sub(r"""/\*.*?\*/|//[^\n]*|"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'""",
                  lambda m: " " + "\n" * m[0].count("\n"), source.read_text(), flags=re.S)
    bodies = {m[1]: m for m in re.finditer(
        r"\b(client_\w+)\s*\([^;{}]*\)\s*\{(.*?)^\}", code, re.M | re.S)}
    references = {}
    for line, text in enumerate(proof.read_text().splitlines(), 1):
        for name in re.findall(r"\bimpl_(client_\w+)\b", text):
            references.setdefault(name, line)
    if not bodies or bodies.keys() != references.keys():
        diff = sorted(bodies.keys() ^ references.keys())
        raise SystemExit(f"{directory}: C/proof wrapper mismatch {diff}")
    for name, body in bodies.items():
        for call in re.finditer(r"\b(Py\w+)\s*\)?\s*\(", body[2]):
            line = 1 + code.count("\n", 0, body.start(2) + call.start())
            yield call[1], source, line, name, f"{proof}:{references[name]}"



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=os.environ.get("SNAKEEYES_ABI_MANIFEST"))
    parser.add_argument("--prefix", default="", help="restrict to names starting with this prefix")
    parser.add_argument("--list", choices=["covered", "missing", "clients"],
                        help="list names or show each C call and its first Proof.v reference")
    parser.add_argument("--require-complete", action="store_true",
                        help="fail if any selected target name is missing")
    args = parser.parse_args()
    if not args.manifest:
        parser.error("run inside nix develop or supply --manifest")
    available = target_functions(args.manifest)
    directories = [Path(line).parent for line in Path("_CoqProject").read_text().splitlines()
                   if line.endswith("/Code.v")]
    calls = [call for directory in directories for call in client_calls(directory)]
    used = {call[0] for call in calls}
    if used - available:
        raise SystemExit(f"Calls outside the target function manifest: {sorted(used - available)}")
    target = {name for name in available if name.startswith(args.prefix)}
    print(f"{len(target & used)}/{len(target)} function names in client examples, "
          f"{len(target - used)} remaining")
    if args.list == "clients":
        for symbol, source, line, wrapper, proof in sorted(calls):
            if symbol in target:
                print(symbol, f"{source}:{line}", wrapper, proof, sep="\t")
    elif args.list:
        for name in sorted(target - used if args.list == "missing" else target & used):
            print(name)
    if args.require_complete and target - used:
        raise SystemExit(f"Missing client calls: {sorted(target - used)}")


if __name__ == "__main__":
    main()
