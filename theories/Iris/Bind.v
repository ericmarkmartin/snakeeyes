From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.

(* A program with its input already supplied is a binding on unit.
   The continuation may retain the input, intermediate results and
   any linear frame while the next operation runs. *)
Definition program Σ A := binding Σ unit A.

Section Bind.
  Context {Σ : gFunctors} {I A B : Type}.

  Definition finish (r : A) : program Σ A.
  Proof.
    refine {| run := λ _ Φ, Φ r |}.
    iIntros (u Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Definition invoke (entry : binding Σ I A) (arg : I)
      (next : A -> program Σ B) : program Σ B.
  Proof.
    refine {| run := λ _ Φ, run entry arg (λ r, run (next r) tt Φ) |}.
    iIntros (u Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (r) "H". by iApply (run_wand with "H Hk").
  Defined.

  Definition dispatch (body : I -> program Σ A) : binding Σ I A.
  Proof.
    refine {| run := λ x Φ, run (body x) tt Φ |}.
    iIntros (x Φ Ψ) "H Hk". by iApply (run_wand with "H Hk").
  Defined.
End Bind.
