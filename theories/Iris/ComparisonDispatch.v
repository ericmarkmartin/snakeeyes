From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Operators Calls Comparison.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Comparison.

Section Dispatch.
  Context {Σ : gFunctors} {W O H E Tag : Type}.
  Variable model : comparison_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable denotes : Tag -> comparison -> Prop.
  Local Notation args := (H * H * Tag)%type.
  Local Notation result := (api_result O E).
  Local Notation route_result := (api_result (option O) E).
  Local Notation pair p x q y := (receiver p x ∗ receiver q y)%I.

  (* A temporary object on success can be published by an object
     binding or consumed internally by the Boolean entry. *)
  Definition comparison_owned_spec (entry : binding Σ args result) : iProp Σ :=
    (□ ∀ p q tag x y op w, ⌜denotes tag op⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       run_effect runtime entry (p,q,tag) (compare_call model op x y) w
         (λ out _, pair p x q y ∗ success_refs hold out))%I.

  Lemma comparison_public entry :
    comparison_owned_spec entry -∗ generic_rich_spec model runtime receiver denotes entry.
  Proof.
    iIntros "#Hentry !>" (p q tag x y op w Htag) "Hp Hq Hw".
    iApply (run_effect_wand with "(Hentry [//] Hp Hq Hw)").
    iIntros (out after _) "[$ _]".
  Qed.

  Definition comparison_enter_spec (enter : binding Σ args (api_result unit E)) : iProp Σ :=
    (□ ∀ p q tag x y op w, ⌜denotes tag op⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       run_effect runtime enter (p,q,tag) (enter_comparison model) w
        (λ _ _, pair p x q y))%I.

  Definition comparison_order_spec (order : binding Σ args bool) : iProp Σ :=
    (□ ∀ p q tag x y op w, ⌜denotes tag op⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       run order (p,q,tag) (λ reverse, ⌜reverse = prefer_reverse model w x y⌝ ∗
         pair p x q y ∗ runtime w None))%I.

  Definition comparison_slot_spec (slots : bool -> binding Σ args route_result) : iProp Σ :=
    (□ ∀ p q tag x y op reverse w, ⌜denotes tag op⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       run_effect runtime (slots reverse) (p,q,tag) (attempt model op x y reverse) w
         (λ out _, pair p x q y ∗ success_refs (accepted_ref hold) out))%I.

  Definition comparison_fallback_spec (fallback : binding Σ args result) : iProp Σ :=
    (□ ∀ p q tag x y op w, ⌜denotes tag op⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       run_effect runtime fallback (p,q,tag) (Calls.fallback model op x y) w
         (λ out _, pair p x q y ∗ success_refs hold out))%I.

  Definition rich_binding (enter : binding Σ args (api_result unit E))
      (order : binding Σ args bool) (slots : bool -> binding Σ args route_result)
      (fallback : binding Σ args result) : binding Σ args result.
  Proof.
    refine {| run := λ a Φ, run enter a (λ out, match out with
    | Raised e => Φ (Raised e)
    | Returned _ => run order a (λ reverse,
        run (phase_binding slots fallback (comparison_order reverse)) a Φ)
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([u|e]) "H";
      last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (reverse) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_comparison enter order slots fallback :
    comparison_enter_spec enter -∗ comparison_order_spec order -∗
    comparison_slot_spec slots -∗ comparison_fallback_spec fallback -∗
    comparison_owned_spec (rich_binding enter order slots fallback).
  Proof.
    iIntros "#Henter #Horder #Hslots #Hfallback !>" (p q tag x y op w Htag) "Hp Hq Hw".
    iApply (run_wand enter with "(Henter [//] Hp Hq Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Henter) "([Hp Hq] & Hw)".
    destruct out as [[]|e]; last first.
    { iExists mid. iFrame. iPureIntro. by apply RecursionError. }
    iApply (run_wand order with "(Horder [//] Hp Hq Hw)"). iIntros (reverse) "H".
    iDestruct "H" as "(-> & Hpair & Hw)".
    iPoseProof (run_operator_phase runtime (pair p x q y) hold (attempt model op x y)
      (Calls.fallback model op x y) slots fallback (p,q,tag)
      (comparison_order (prefer_reverse model mid x y)) mid with "[] [] Hpair Hw") as "Hphase".
    { iIntros "!>" (reverse next _) "[Hp Hq] Hw".
      iApply ("Hslots" $! p q tag x y op reverse next with "[//] Hp Hq Hw"). }
    { iIntros "!>" (next) "[Hp Hq] Hw".
      iApply ("Hfallback" $! p q tag x y op next with "[//] Hp Hq Hw"). }
    iApply (run_wand with "Hphase"). iIntros (out) "H".
    iDestruct "H" as (after Hphase) "[Hout Hw]".
    iExists after. iFrame. iPureIntro. eapply CompareSlots; eassumption.
  Qed.

  Definition identity_spec (test : binding Σ args (option bool)) : iProp Σ :=
    (□ ∀ p q tag x y op w, ⌜denotes tag op⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       run test (p,q,tag) (λ selected, ⌜selected = identity_shortcut model op x y⌝ ∗
         pair p x q y ∗ runtime w None))%I.

  Definition comparison_truth_spec (convert : binding Σ O (api_result bool E)) : iProp Σ :=
    (□ ∀ obj w, hold obj -∗ runtime w None -∗
       run_effect runtime convert obj (truth_and_release model obj) w (λ _ _, emp))%I.

  Definition rich_bool_binding (test : binding Σ args (option bool)) (rich : binding Σ args result)
      (convert : binding Σ O (api_result bool E)) : binding Σ args (api_result bool E).
  Proof.
    refine {| run := λ a Φ, run test a (λ selected, match selected with
    | Some b => Φ (Returned b)
    | None => run (chain_binding rich convert) a Φ
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([b|]) "H";
      [by iApply "Hk"|by iApply (run_wand with "H Hk")].
  Defined.

  Lemma implement_comparison_bool test rich convert :
    identity_spec test -∗ comparison_owned_spec rich -∗ comparison_truth_spec convert -∗
    generic_rich_bool_spec model runtime receiver denotes (rich_bool_binding test rich convert).
  Proof.
    iIntros "#Htest #Hrich #Hconvert !>" (p q tag x y op w Htag) "Hp Hq Hw".
    iApply (run_wand test with "(Htest [//] Hp Hq Hw)"). iIntros (selected) "H".
    iDestruct "H" as "(%Hchoice & [Hp Hq] & Hw)".
    destruct selected as [b|].
    - iExists w. iFrame. iPureIntro. by rewrite compare_bool_effect -Hchoice.
    - iAssert (run_effect runtime (chain_binding rich convert) (p,q,tag)
        (chain (compare_call model op x y) (truth_and_release model)) w
        (λ _ _, pair p x q y))%I with "[Hp Hq Hw]" as "Hchain".
      { iApply (run_chain with "(Hrich [//] Hp Hq Hw) []").
        - iIntros (e after _) "[$ _]".
        - iIntros (v mid _) "[Hpair Hv] Hw".
          iApply (run_effect_wand with "(Hconvert Hv Hw)"). iIntros (out after _) "_". done. }
      iApply (run_wand with "Hchain"). iIntros (out) "H".
      iDestruct "H" as (after Hchain) "[Hpair Hw]".
      iExists after. iFrame. iPureIntro. by rewrite compare_bool_effect -Hchoice.
  Qed.
End Dispatch.
