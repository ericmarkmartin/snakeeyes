From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length LengthConversion ExceptionFilter LengthHint.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods LengthConversion
  OperatorPhase ExceptionFilter.

Section Estimate.
  Context {Σ : gFunctors} {W O E : Type} {maximum : Z}.
  Variable m : hint_protocol W O E maximum.
  Variable default : length_value maximum.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation len := (length_value maximum).
  Local Notation result := (api_result len E).
  Local Notation operation := (binding Σ O result).
  Local Notation release := (release_hint m).
  Local Notation maybe A := (binding Σ O (api_result (option A) E)).
  Local Notation refs := (success_refs (accepted_ref hold)).
  Variable measure : maybe len.
  Variable lookup : maybe O.
  Variable invoke : binding Σ O (api_result O E).
  Variable drop : binding Σ O unit.
  Variable test : binding Σ E bool.
  Variable clear : binding Σ E unit.
  Variable decode : operation.

  Definition measure_spec :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime measure x (try_length m x) w (λ _ _, hold x))%I.
  Definition lookup_spec :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime lookup x (lookup_hint m x) w (λ out _, hold x ∗ refs out))%I.
  Definition invoke_spec :=
    (□ ∀ method w, hold method -∗ runtime w None -∗
      run_effect runtime invoke method (call_hint m method) w
        (λ out _, hold method ∗ success_refs hold out))%I.
  Local Notation check := (exception_test_spec runtime (type_error m) test).
  Local Notation dismissing :=
    (exception_clear_spec runtime (type_error m) (dismiss m) clear).
  Local Notation dropping := (drop_value_spec runtime hold release drop).
  Local Notation decoding := (length_conversion_spec runtime hold maximum (convert m default) decode).
  Local Notation fallback := (pure_binding (λ _ : unit, default)).
  Local Notation no_reference := (λ _ : len, emp%I).
  Local Notation before := (filter_binding measure test clear).
  Local Notation bound := (catch_binding (cleanup_binding invoke drop) test clear).

  Definition invoke_binding := chain_binding bound (optional_binding decode fallback).
  Definition search_binding := chain_binding lookup (optional_binding invoke_binding fallback).
  Definition secondary_binding x :=
    optional_binding (pure_binding (@id len)) (reindex_binding search_binding (λ _ : unit, x)).
  Definition entry :=
    dependent_binding (λ x, chain_binding before (secondary_binding x)).

  Definition hint_spec (hint : operation) :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime hint x (estimate m default x) w (λ _ _, hold x))%I.

  Lemma run_primary x w :
    measure_spec -∗ check -∗ dismissing -∗ hold x -∗ runtime w None -∗
    run_effect runtime before x (primary m x) w (λ _ _, hold x).
  Proof.
    iIntros "#Hmeasure #Htest #Hclear Hx Hw".
    iPoseProof (run_filter runtime (type_error m) (dismiss m) no_reference
      measure test clear x w (try_length m x) (hold x) with "Htest Hclear [Hx Hw]") as "H".
    { iApply (run_effect_wand with "(Hmeasure Hx Hw)").
      by iIntros ([[n|]|e] after _) "$". }
    iApply (run_effect_wand with "H"). by iIntros (out last _) "[$ _]".
  Qed.

  Lemma run_bound method w :
    invoke_spec -∗ dropping -∗ check -∗ dismissing -∗ hold method -∗ runtime w None -∗
    run_effect runtime bound method (call m method) w (λ out _, emp ∗ refs out).
  Proof.
    iIntros "#Hinvoke #Hdrop #Htest #Hclear Hmethod Hw".
    iApply (run_catch runtime (type_error m) (dismiss m) hold
      (cleanup_binding invoke drop) test clear method w _ emp%I
      with "Htest Hclear [Hmethod Hw]").
    iApply (run_cleanup with "(Hinvoke Hmethod Hw) []").
    iIntros (r first _) "[Hmethod Hr] Hw".
    iApply (run_wand drop with "(Hdrop Hmethod Hw)"). iIntros (_) "H".
    iDestruct "H" as (last Hdrop) "Hw". iExists last. by iFrame.
  Qed.

  Lemma run_invoke method w :
    invoke_spec -∗ dropping -∗ check -∗ dismissing -∗ decoding -∗
    hold method -∗ runtime w None -∗
    run_effect runtime invoke_binding method (LengthHint.invoke m default method) w (λ _ _, emp).
  Proof.
    iIntros "#Hi #Hd #Ht #Hc #Hdecode Hmethod Hw".
    iPoseProof (run_bound method w with "Hi Hd Ht Hc Hmethod Hw") as "H".
    iApply (run_chain with "H []").
    - by iIntros (e mid _) "_".
    - iIntros ([x|] mid _) "[_ Hx] Hw".
      + by iApply ("Hdecode" with "Hx Hw").
      + iExists mid. by iFrame.
  Qed.

  Lemma run_search x w :
    lookup_spec -∗ invoke_spec -∗ dropping -∗ check -∗ dismissing -∗ decoding -∗
    hold x -∗ runtime w None -∗
    run_effect runtime search_binding x (search m default x) w (λ _ _, hold x).
  Proof.
    iIntros "#Hlookup #Hi #Hd #Ht #Hc #Hdecode Hx Hw".
    iApply (run_chain with "(Hlookup Hx Hw) [] []").
    - by iIntros (e mid _) "[$ _]".
    - iIntros ([method|] mid _) "[Hx Hmethod] Hw".
      + iPoseProof (run_invoke method mid with "Hi Hd Ht Hc Hdecode Hmethod Hw") as "H".
        iApply (run_effect_wand with "H"). by iIntros (out last _) "_".
      + iExists mid. by iFrame.
  Qed.

  Lemma implementation :
    measure_spec -∗ lookup_spec -∗ invoke_spec -∗ dropping -∗ check -∗ dismissing -∗
    decoding -∗ hint_spec entry.
  Proof.
    iIntros "#Hmeasure #Hlookup #Hi #Hd #Ht #Hc #Hdecode !>" (x w) "Hx Hw".
    iPoseProof (run_primary x w with "Hmeasure Ht Hc Hx Hw") as "H".
    iApply (run_chain runtime before (secondary_binding x) x _ (secondary m default x)
      w _ _ with "H []").
    - by iIntros (e mid _) "$".
    - iIntros ([n|] mid _) "Hx Hw".
      + iExists mid. by iFrame.
      + iApply (run_search x mid with "Hlookup Hi Hd Ht Hc Hdecode Hx Hw").
  Qed.
End Estimate.
