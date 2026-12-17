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

Section Refinement.
  Context {Σ : gFunctors} {W H O R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Implicit Types (source target : O -> effect W R E)
    (valid required : W -> O -> Prop) (entry : binding Σ H (api_result R E)).

  (* Both the precondition and inclusion of effects concern only
     inputs admitted by the caller's contract. *)
  Lemma refine valid required source target entry :
    (∀ w x,required w x -> valid w x) ->
    (∀ w x,required w x -> ∀ out t,source x w out t -> target x w out t) ->
    guarded_unary runtime receiver valid source entry -∗
    guarded_unary runtime receiver required target entry.
  Proof.
    intros Hvalid Hstep. iIntros "#H !>" (p x w Hr) "Hx Hw".
    iPoseProof ("H" $! p x w with "[] Hx Hw") as "Hrun"; first by iPureIntro; apply Hvalid.
    iApply (run_wand with "Hrun"). iIntros (out) "Hr".
    iDestruct "Hr" as (t Ho) "[Hx Hw]".
    iExists t. iFrame. iPureIntro. by apply (Hstep w x Hr).
  Qed.

  Lemma equiv valid source target entry :
    (∀ w x,valid w x -> ∀ out t,source x w out t ↔ target x w out t) ->
    guarded_unary runtime receiver valid source entry ⊣⊢
    guarded_unary runtime receiver valid target entry.
  Proof.
    intros Hstep. iSplit; iApply refine; try done; intros w x Hv out t; by apply Hstep.
  Qed.
End Refinement.
