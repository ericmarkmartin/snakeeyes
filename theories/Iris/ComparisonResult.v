From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Methods MethodComparison.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase ComparisonDispatch
  LengthConversion.

Section Results.
  Context {Σ : gFunctors} `{Countable Id} {W E : Type}.
  Variable protocol : comparison_protocol W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation marker := (declined_object protocol).
  Local Notation drop := (release_comparison protocol).
  Local Notation result := (api_result (option Id) E).
  Local Notation refs := (success_refs (accepted_ref hold)).

  Definition marker_test_spec (test : binding Σ Id bool) : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗ run test value (λ b,
      ⌜b = bool_decide (value = marker)⌝ ∗ hold value ∗ runtime w None))%I.

  Definition inspect_binding (test : binding Σ Id bool) (release : binding Σ Id unit)
      : binding Σ Id result.
  Proof.
    refine {| run := λ value Φ, run test value (λ b,
      if b then run release value (λ _, Φ (Returned None)) else Φ (Returned (Some value))) |}.
    iIntros (value Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([|]) "H".
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
    - by iApply "Hk".
  Defined.

  Definition inspect_spec (entry : binding Σ Id result) : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗
      run_effect runtime entry value (inspect_result protocol value) w (λ out _, refs out))%I.

  Lemma implement_inspect test release :
    marker_test_spec test -∗ drop_value_spec runtime hold drop release -∗
    inspect_spec (inspect_binding test release).
  Proof.
    iIntros "#Htest #Hdrop !>" (value w) "Hv Hw".
    iApply (run_wand test with "(Htest Hv Hw)"). iIntros (b) "(-> & Hv & Hw)".
    rewrite /inspect_result. case_bool_decide as Hmarker.
    - subst value. iApply (run_wand with "(Hdrop Hv Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
    - iExists w. by iFrame.
  Qed.

  Definition marker_spec (source : binding Σ unit Id) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run source tt (λ obj,
      ⌜obj = marker⌝ ∗ hold obj ∗ runtime w None))%I.

  Definition decline_binding (source : binding Σ unit Id) (inspect : binding Σ Id result)
      : binding Σ unit result.
  Proof.
    refine {| run := λ u Φ, run source u (λ obj, run inspect obj Φ) |}.
    iIntros (u Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (obj) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Definition decline_spec (entry : binding Σ unit result) : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      run_effect runtime entry tt (consume_decline protocol) w (λ out _, refs out))%I.

  Lemma implement_decline source inspect :
    marker_spec source -∗ inspect_spec inspect -∗ decline_spec (decline_binding source inspect).
  Proof.
    iIntros "#Hsource #Hinspect !>" (w) "Hw".
    iApply (run_wand source with "(Hsource Hw)"). iIntros (obj) "(-> & Hv & Hw)".
    iPoseProof ("Hinspect" with "Hv Hw") as "H".
    by iEval (rewrite /inspect_result bool_decide_true //) in "H".
  Qed.

  Definition checked_truth_spec (test : binding Σ Id (api_result bool E)) : iProp Σ :=
    (□ ∀ obj w, hold obj -∗ runtime w None -∗
      run_effect runtime test obj (result_truth protocol obj) w (λ _ _, hold obj))%I.

  Lemma implement_checked_truth {Slot} (methods : method_model W Id Slot E) test release :
    checked_truth_spec test -∗ drop_value_spec runtime hold drop release -∗
    comparison_truth_spec (method_comparisons methods protocol) runtime hold
      (cleanup_binding test release).
  Proof.
    iIntros "#Htest #Hdrop !>" (obj w) "Hv Hw".
    iApply (run_cleanup with "(Htest Hv Hw)").
    iIntros (out mid _) "Hv Hw". iApply (run_wand with "(Hdrop Hv Hw)").
    iIntros (u) "H". iDestruct "H" as (after Hrelease) "Hw".
    iExists after. by iFrame.
  Qed.
End Results.
