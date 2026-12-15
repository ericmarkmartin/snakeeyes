From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Loan LengthConversion
  Lookup FilteredLookup.

Section Checks.
  Context {Σ : gFunctors} {W O E A : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable policy : error_policy.
  Local Notation optional := (api_result (option O) E).
  Local Notation refs := (success_refs (accepted_ref hold)).

  Definition discard_spec (release : binding Σ O unit) : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗
      run release value (λ _, ∃ after, ⌜discard_value model value w after⌝ ∗ runtime after None))%I.

  Lemma discard_with_drop drop release :
    (∀ value w after, drop value None w after -> discard_value model value w after) ->
    drop_value_spec runtime hold drop release -∗ discard_spec release.
  Proof.
    intros Hdiscard. iIntros "#Hdrop !>" (value w) "Hv Hw".
    iApply (run_wand with "(Hdrop Hv Hw)"). iIntros (u) "H".
    iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame. by iPureIntro; apply Hdiscard.
  Qed.

  (* Checked presence requires no way to report an unraisable error. *)
  Definition report_spec (notify : binding Σ E unit) : iProp Σ :=
    (□ ∀ e w, ⌜policy = ReportUnraisable⌝ -∗ runtime w (Some e) -∗
      run notify e (λ _, ∃ after, ⌜report model e w after⌝ ∗ runtime after None))%I.

  Definition check_binding (read : binding Σ A optional) (release : binding Σ O unit)
      (notify : binding Σ E unit) : binding Σ A (api_result bool E).
  Proof.
    refine {| run := λ p Φ, run read p (λ out, match out with
    | Returned (Some value) => run release value (λ _, Φ (Returned true))
    | Returned None => Φ (Returned false)
    | Raised e => match policy with
        | Propagate => Φ (Raised e)
        | ReportUnraisable => run notify e (λ _, Φ (Returned false))
        end
    end) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([[value|]|e]) "H".
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
    - by iApply "Hk".
    - destruct policy; first by iApply "Hk".
      iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
  Defined.

  Lemma run_check_optional read release notify p action w (P : iProp Σ) :
    discard_spec release -∗ report_spec notify -∗
    run_effect runtime read p action w (λ out _, P ∗ refs out) -∗
    run_effect runtime (check_binding read release notify) p
      (λ before, check_optional model (action before) policy) w (λ _ _, P).
  Proof.
    iIntros "#Hdrop #Hnotify H". iApply (run_wand read with "H").
    iIntros (out) "H". iDestruct "H" as (mid Hlookup) "[[HP Href] Hw]".
    destruct out as [[value|]|e].
    - iApply (run_wand release with "(Hdrop Href Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
      iPureIntro. by eapply Present; eassumption.
    - iExists mid. iFrame. iPureIntro. by apply Absent.
    - destruct policy.
      + iExists mid. iFrame. iPureIntro. by apply Propagated.
      + iApply (run_wand notify with "(Hnotify [//] Hw)"). iIntros (u) "H".
        iDestruct "H" as (after Hreport) "Hw". iExists after. iFrame.
        iPureIntro. by eapply Reported; eauto.
  Qed.
End Checks.

Section Binding.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable model : lookup_model W O E.
  Variable kind : lookup_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable borrow : O * O -> iProp Σ.
  Variable hold : O -> iProp Σ.

  Lemma implement_presence policy resolve read release notify :
    loan_spec runtime (pair_resources receiver receiver) borrow resolve -∗
    strong_lookup_spec model kind runtime unicode borrow hold read -∗
    discard_spec model runtime hold release -∗ report_spec model runtime policy notify -∗
    presence_spec model runtime receiver unicode kind policy
      (loan_binding resolve (check_binding policy read release notify)).
  Proof.
    iIntros "#Hloan #Hread #Hdrop #Hreport !>" (p q x k w Hvalid) "Hp Hq Hw".
    iPoseProof ("Hloan" $! (p,q) (x,k) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand resolve with "H").
    iIntros (args) "(-> & Ha & Hclose & Hw)".
    iPoseProof (run_check_optional model runtime hold policy read release notify (x,k)
      (optional_lookup model kind x k) w (borrow (x,k))
      with "Hdrop Hreport (Hread [//] Ha Hw)") as "H".
    iApply (run_wand (check_binding policy read release notify) with "H").
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[Ha Hw]".
    iExists after. iFrame. iSplit; first done. by iApply "Hclose".
  Qed.
End Binding.
