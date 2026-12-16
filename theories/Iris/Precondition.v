From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.

Section Precondition.
  Context {Σ : gFunctors} {W O H R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> O -> iProp Σ.
  Local Notation operation := (binding Σ H (api_result R E)).
  Implicit Types (action : O -> effect W R E) (allowed : O -> W -> Prop).

  (* Check the pure premise once, in the world at call entry. The
     usual postcondition restores the loan in the resulting world.
     It does not promise the entry premise remains true. *)
  Definition unary_when allowed action (entry : operation) :=
    (□ ∀ p x w, ⌜allowed x w⌝ -∗ receive p x -∗ runtime w None -∗
      run entry p (unary_post runtime receive action p x w))%I.

  Lemma restrict_unary allowed action (spec : O -> effect W R E) entry :
    (∀ x w r t, allowed x w -> action x w r t -> spec x w r t) ->
    unary_spec runtime receive action entry -∗ unary_when allowed spec entry.
  Proof.
    intros Hstep. iIntros "#Hbody !>" (p x w Hvalid) "Hp Hw".
    iApply (run_wand entry with "(Hbody Hp Hw)"). iIntros (r) "H".
    iDestruct "H" as (t Hrun) "[Hp Hw]". iExists t. iFrame.
    iPureIntro. by apply Hstep.
  Qed.

  Lemma selected_when {Slot : Type} (lookup : W -> O -> option Slot) choice action entry :
    selected_spec runtime receive lookup choice action entry ⊣⊢
    unary_when (λ x w,lookup w x = choice) action entry.
  Proof. done. Qed.
End Precondition.
