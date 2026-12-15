From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ExceptionFilter.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase.

(* The same classification and clearing protocol serves StopIteration,
   KeyError and AttributeError. The caller supplies its own test. *)
Section Filter.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable matches : E -> bool.
  Variable clearance : E -> W -> W -> Prop.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result (option O) E).
  Local Notation refs := (success_refs (accepted_ref hold)).

  Definition exception_test_spec (test : binding Σ E bool) : iProp Σ :=
    (□ ∀ e w, runtime w (Some e) -∗
      run test e (λ b, ⌜b = matches e⌝ ∗ runtime w (Some e)))%I.

  Definition exception_clear_spec (clear : binding Σ E unit) : iProp Σ :=
    (□ ∀ e w, ⌜matches e = true⌝ -∗ runtime w (Some e) -∗
      run clear e (λ _, ∃ after, ⌜clearance e w after⌝ ∗ runtime after None))%I.

  Definition filter_binding (entry : binding Σ H result) (test : binding Σ E bool)
      (clear : binding Σ E unit) : binding Σ H result.
  Proof.
    refine {| run := λ p Φ, run entry p (λ out, match out with
    | Returned item => Φ (Returned item)
    | Raised e => run test e (λ done,
        if done then run clear e (λ _, Φ (Returned None)) else Φ (Raised e))
    end) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([item|e]) "H".
    - by iApply "Hk".
    - iApply (run_wand with "H"). iIntros ([|]) "H".
      + iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
      + by iApply "Hk".
  Defined.

  Lemma run_filter entry test clear p w action (P : iProp Σ) :
    exception_test_spec test -∗ exception_clear_spec clear -∗
    run_effect runtime entry p action w (λ out _, P ∗ refs out) -∗
    run_effect runtime (filter_binding entry test clear) p
      (filter_exception matches clearance action) w (λ out _, P ∗ refs out).
  Proof.
    iIntros "#Htest #Hclear Hentry".
    iApply (run_wand entry with "Hentry"). iIntros (raw) "H".
    iDestruct "H" as (mid Hraw) "([Hp Hrefs] & Hw)". destruct raw as [item|e].
    - iExists mid. iFrame. iPureIntro. by exists (Returned item), mid.
    - iApply (run_wand test with "(Htest Hw)"). iIntros (b) "(-> & Hw)".
      destruct (matches e) eqn:Hmatch.
      + iApply (run_wand clear with "(Hclear [//] Hw)"). iIntros (u) "H".
        iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
        iPureIntro. exists (Raised e), mid. split; first done. by rewrite /filter_result Hmatch.
      + iExists mid. iFrame. iPureIntro. exists (Raised e), mid.
        split; first done. by rewrite /filter_result Hmatch.
  Qed.

  Definition catch_binding (entry : binding Σ H (api_result O E))
      (test : binding Σ E bool) (clear : binding Σ E unit) :=
    filter_binding (chain_binding entry (pure_binding Some)) test clear.

  Lemma run_catch entry test clear p w action (P : iProp Σ) :
    exception_test_spec test -∗ exception_clear_spec clear -∗
    run_effect runtime entry p action w (λ out _, P ∗ success_refs hold out) -∗
    run_effect runtime (catch_binding entry test clear) p
      (catch_missing matches clearance action) w (λ out _, P ∗ refs out).
  Proof.
    iIntros "#Htest #Hclear Hentry". iApply (run_filter with "Htest Hclear").
    iApply (run_chain runtime entry (pure_binding Some) p action (λ x, succeed (Some x))
      w (λ out _, P ∗ success_refs hold out)%I with "Hentry []").
    - by iIntros (e mid _) "$".
    - iIntros (x mid _) "HQ Hw". by iApply (run_succeed with "Hw HQ").
  Qed.
End Filter.
