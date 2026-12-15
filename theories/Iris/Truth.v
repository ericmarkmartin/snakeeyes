From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.Iris Require Import Contract.

Section Truth.
  Context {Σ : gFunctors} {W O H Slot E : Type} {maximum : Z}.
  Variable slots : W -> O -> option Slot * option Slot.
  Local Notation result := (api_result bool E).
  Local Notation length_result := (api_result (length_value maximum) E).
  Variable invoke_bool : Slot -> O -> W -> result -> W -> Prop.
  Variable invoke_len : Slot -> O -> W -> length_result -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition generic_truth_spec (entry : binding Σ H result) : iProp Σ :=
    unary_spec runtime receiver (truth_call slots invoke_bool invoke_len) entry.

  Lemma run_default_truth entry p x w :
    select_truth (slots w x) = DefaultTrue ->
    generic_truth_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned true⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hroute) "Hapi Hp Hw".
    iApply (run_unary_known runtime receiver _ entry p x w (Returned true) w with "Hapi Hp Hw").
    intros out after Hcall. eapply truth_default_result; eassumption.
  Qed.

  Lemma run_truth_bool entry p x w s :
    select_truth (slots w x) = BoolSlot s ->
    generic_truth_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (unary_post runtime receiver (invoke_bool s) p x w).
  Proof.
    iIntros (Hroute) "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hcall) "Hp Hw". iExists after. iFrame. iPureIntro.
    destruct Hcall; congruence.
  Qed.

  Definition length_action s x w out after :=
    exists r, out = length_truth r /\ invoke_len s x w r after.

  Lemma run_truth_length entry p x w s :
    select_truth (slots w x) = LengthSlot s ->
    generic_truth_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (unary_post runtime receiver (length_action s) p x w).
  Proof.
    iIntros (Hroute) "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hcall) "Hp Hw". iExists after. iFrame. iPureIntro.
    destruct Hcall as [|t r after Ht Hi|]; try congruence.
    assert (t = s) by congruence. subst t. by exists r.
  Qed.

  Variable bool_handlers : Slot -> binding Σ H result.
  Variable len_handlers : Slot -> binding Σ H length_result.

  Definition truth_choice w x := Some (select_truth (slots w x)).

  (* The wrapper chooses exactly one branch. A length handler's result
     is converted only after it returns. A raised error passes through. *)
  Definition truth_handler p x w (Φ : result -> iProp Σ) : iProp Σ :=
    match select_truth (slots w x) with
    | BoolSlot s => run (bool_handlers s) p Φ
    | LengthSlot s => run (len_handlers s) p (λ r, Φ (length_truth r))
    | DefaultTrue => Φ (Returned true)
    end.

  Definition forwards_truth (entry : binding Σ H result) : iProp Σ :=
    (□ ∀ p x w Φ, receiver p x -∗ runtime w None -∗
      (receiver p x -∗ runtime w None -∗ truth_handler p x w Φ) -∗ run entry p Φ)%I.

  Lemma implement_truth entry :
    forwards_truth entry -∗
    (□ ∀ s, selected_spec runtime receiver truth_choice (Some (BoolSlot s))
      (invoke_bool s) (bool_handlers s)) -∗
    (□ ∀ s, selected_spec runtime receiver truth_choice (Some (LengthSlot s))
      (invoke_len s) (len_handlers s)) -∗
    generic_truth_spec entry.
  Proof.
    iIntros "#Hentry #Hbool #Hlen !>" (p x w) "Hp Hw".
    iApply ("Hentry" with "Hp Hw"). iIntros "Hp Hw". rewrite /truth_handler.
    destruct (select_truth (slots w x)) as [s|s|] eqn:Hroute.
    - iPoseProof ("Hbool" $! s p x w with "[] Hp Hw") as "Hcall".
      { iPureIntro. by rewrite /truth_choice Hroute. }
      iApply (run_wand with "Hcall"). iIntros (out) "Hpost".
      iDestruct "Hpost" as (after Hout) "[Hp Hw]". iExists after. iFrame.
      iPureIntro. eapply TruthBool; eassumption.
    - iPoseProof ("Hlen" $! s p x w with "[] Hp Hw") as "Hcall".
      { iPureIntro. by rewrite /truth_choice Hroute. }
      iApply (run_wand with "Hcall"). iIntros (r) "Hpost".
      iDestruct "Hpost" as (after Hout) "[Hp Hw]". iExists after. iFrame "Hp".
      iSplit; first by iPureIntro; eapply TruthLength; eassumption.
      by destruct r.
    - iExists w. iFrame. iPureIntro. by apply TruthDefault.
  Qed.
End Truth.
