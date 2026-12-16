"""Regression tests for the post-compilation audit, including negative cases."""
import runpy
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def compile_module(root, path, text):
    (root / path).write_text(text)
    subprocess.run(["rocq", "compile", "-q", "-Q", "examples/a", "SnakeEyes.Examples.A",
                    "-Q", "examples/b", "SnakeEyes.Examples.B", path], cwd=root, stdout=subprocess.DEVNULL, check=True)


def test(checker):
    proof_tuple = runpy.run_path(str(checker))["proof_tuple"]
    for size in (1, 2, 3, 15, 16, 17, 137, 8193):
        names = [f"M.x_{i}" for i in range(size)]
        flat = proof_tuple(names).translate(str.maketrans("", "", "()@"))
        assert flat.split(",\n") == names
    with TemporaryDirectory() as work:
        root = Path(work)
        lines = []
        for label in ("A", "B"):
            directory = "examples/" + label.lower()
            (root / directory).mkdir(parents=True)
            lines.extend([f"-Q {directory} SnakeEyes.Examples.{label}",
                          f"{directory}/Code.v", f"{directory}/Proof.v"])
        lines.append("examples/a/KeywordCode.v")
        (root / "_CoqProject").write_text("\n".join(lines) + "\n")
        for label in ("a", "b"):
            compile_module(root, f"examples/{label}/Code.v", "Definition impl_client_get := 2.\n")
        compile_module(root, "examples/a/Proof.v", """
From SnakeEyes.Examples.A Require Import Code.
Definition wrapper := impl_client_get.
Lemma by_helper : wrapper = 2. Proof. reflexivity. Qed.
""")
        for term, expected in [
            ("impl_client_get", None),
            ("2", "SnakeEyes.Examples.B.Code.impl_client_get"),
            ("impl_client_get", "unproved"),
            ("impl_client_get", "unchecked_keyword"),
        ]:
            # Modules with names like KeywordCode must contribute proofs.
            keyword = "unchecked_keyword" if expected == "unchecked_keyword" else "I"
            compile_module(root, "examples/a/KeywordCode.v", f"""
Axiom unchecked_keyword : True.
Lemma keyword : True. Proof. exact {keyword}. Qed.
""")
            # A Check command alone must never count as a dependency.
            closed = "unproved" if expected == "unproved" else "I"
            compile_module(root, "examples/b/Proof.v", f"""
From SnakeEyes.Examples.B Require Import Code.
Axiom unproved : True.
Check impl_client_get.
Lemma first : True. Proof. exact I. Qed.
Lemma use : {term} = 2. Proof. reflexivity. Qed.
Module Nested.
Lemma last : True. Proof. exact {closed}. Qed.
End Nested.
""")
            result = subprocess.run([sys.executable, str(checker)], cwd=root,
                                    capture_output=True, text=True)
            if expected is None:
                assert result.returncode == 0 and "2 generated client bodies" in result.stdout, result
                assert "5 named proofs closed" in result.stdout, result
            else:
                assert result.returncode and expected in result.stderr, result


if __name__ == "__main__":
    test(Path(sys.argv[1]).resolve())
