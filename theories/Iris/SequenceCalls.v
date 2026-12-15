From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.

(* A two-call implementation, with the second argument selected by the
   original input and the first result. Neither binding needs a language
   expression in the shared contract. *)
Definition sequence_calls {Σ : gFunctors} {Input A X B Y : Type}
    (first : binding Σ A X) (second : binding Σ B Y)
    (start : Input -> A) (resume : Input -> X -> B) : binding Σ Input Y.
Proof.
  refine {| run := λ a Φ, run first (start a) (λ x, run second (resume a x) Φ) |}.
  iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
  iIntros (x) "H". by iApply (run_wand with "H").
Defined.
