From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Argument.

Section Guard.
  Context {Σ : gFunctors} {W H O R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable valid : W -> O -> Prop.
  Variable action : O -> effect W R E.
  Variable entry : binding Σ H (api_result R E).

  (* The condition is checked in the world at the point of entry.
     Returning a loan gives no promise that the condition still holds. *)
  Definition guarded_unary : iProp Σ :=
    (□ ∀ h x w,⌜valid w x⌝ -∗ receiver h x -∗ runtime w None -∗
      run_effect runtime entry h (action x) w (λ _ _,receiver h x))%I.

  Lemma guard : unary_spec runtime receiver action entry -∗ guarded_unary.
  Proof. iIntros "#H !>" (h x w _) "Hx Hw". by iApply ("H" with "Hx Hw"). Qed.

  Lemma unguard :
    (∀ w x,valid w x) -> guarded_unary -∗ unary_spec runtime receiver action entry.
  Proof. intros Hvalid. iIntros "#H !>" (h x w) "Hx Hw". by iApply ("H" with "[] Hx Hw"). Qed.

End Guard.

Section Arguments.
  Context {Σ : gFunctors} {W H O R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable valid : W -> O -> Prop.
  Variable action : O -> effect W R E.
  Variable entry : binding Σ H (api_result R E).

  Context {K A : Type}.
  Variable handles : K -> H.
  Variable objects : A -> O.
  Variable resources : K -> A -> iProp Σ.

  (* Specialize an argument by supplying fixed components and
     recovering the original resources when the whole loan returns. *)
  Lemma project :
    (∀ h x,resources h x -∗ receiver (handles h) (objects x) ∗
      (receiver (handles h) (objects x) -∗ resources h x)) ->
    guarded_unary runtime receiver valid action entry -∗
    guarded_unary runtime resources (λ w x,valid w (objects x)) (λ x,action (objects x))
      (reindex_binding entry handles).
  Proof.
    intros Hsplit. iIntros "#H !>" (h x w Hv) "Ha Hw".
    iDestruct (Hsplit with "Ha") as "[Hx Hrestore]".
    iPoseProof ("H" with "[//] Hx Hw") as "Hrun".
    iApply (run_effect_wand with "Hrun"). by iIntros (out after _) "Hx"; iApply "Hrestore".
  Qed.
End Arguments.
