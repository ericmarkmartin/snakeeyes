From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length LengthConversion ExceptionFilter LengthHint.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods LengthConversion
  OperatorPhase ExceptionFilter.
Local Open Scope Z_scope.

Section Validation.
  Context {Σ : gFunctors} {W O E : Type} {maximum : Z}.
  Variable m : hint_protocol W O E maximum.
  Variable default : length_value maximum.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation len := (length_value maximum).
  Local Notation result := (api_result len E).
  Local Notation operation := (binding Σ O result).
  Local Notation release := (release_hint m).
  Variable read : binding Σ O hint_view.
  Variable drop : binding Σ O unit.
  Variable fault : binding Σ length_fault result.
  Variable invalid : operation.

  Definition read_spec :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run read x (λ kind, ⌜kind = classify_hint m w x⌝ ∗ hold x ∗ runtime w None))%I.
  Definition invalid_spec :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime invalid x (reject (bad_type m x)) w (λ _ _, hold x))%I.

  Definition check (kind : hint_view) : operation :=
    match kind with
    | Declined => cleanup_binding (pure_binding (λ _, default)) drop
    | NotInteger => cleanup_binding invalid drop
    | Integer n => if n <? -(maximum+1)
        then cleanup_binding (reindex_binding fault (λ _, LengthOverflow)) drop
        else reindex_binding (finish_binding maximum drop fault) (λ x, (x,n))
    end.

  Definition convert_binding : operation.
  Proof.
    refine {| run := λ x Φ, run read x (λ kind, run (check kind) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand read with "H"). iIntros (kind) "H".
    by iApply (run_wand (check kind) with "H Hk").
  Defined.

  Local Notation dropping := (drop_value_spec runtime hold release drop).
  Local Notation errors := (length_fault_spec runtime maximum (invalid_length m) fault).

  Lemma run_check kind x w :
    dropping -∗ errors -∗ invalid_spec -∗ hold x -∗ runtime w None -∗
    run_effect runtime (check kind) x (inspect m default x kind) w (λ _ _, emp).
  Proof.
    iIntros "#Hdrop #Hfault #Hbad Hx Hw".
    destruct kind as [|n|]; rewrite /check /inspect.
    - iPoseProof (run_succeed runtime (λ _ : O, default) x w (λ _ _, hold x)
        with "Hw Hx") as "H".
      iApply (run_cleanup with "H []"). iIntros (out mid _) "Hx Hw".
      iApply (run_wand drop with "(Hdrop Hx Hw)"). iIntros (_) "H".
      iDestruct "H" as (last Hstep) "Hw". iExists last. by iFrame.
    - destruct (n <? -(maximum+1)); last first.
      { iApply (run_finish_length runtime hold maximum release (invalid_length m)
          drop fault (x,n) w with "Hdrop Hfault Hx Hw"). }
      iPoseProof ("Hfault" $! LengthOverflow w with "Hw") as "H".
      iApply (run_cleanup runtime (reindex_binding fault (λ _ : O, LengthOverflow))
        drop x _ release w (λ _ _, emp)%I _ with "H [Hx]").
      iIntros (out mid _) "_ Hw". iApply (run_wand drop with "(Hdrop Hx Hw)").
      iIntros (_) "H". iDestruct "H" as (last Hstep) "Hw". iExists last. by iFrame.
    - iApply (run_cleanup with "(Hbad Hx Hw) []").
      iIntros (out mid _) "Hx Hw". iApply (run_wand drop with "(Hdrop Hx Hw)").
      iIntros (_) "H". iDestruct "H" as (last Hstep) "Hw". iExists last. by iFrame.
  Qed.

  Lemma convert_ok :
    read_spec -∗ dropping -∗ errors -∗ invalid_spec -∗
    length_conversion_spec runtime hold maximum (convert m default) convert_binding.
  Proof.
    iIntros "#Hread #Hdrop #Hfault #Hbad !>" (x w) "Hx Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (kind) "(-> & Hx & Hw)".
    by iApply (run_check with "Hdrop Hfault Hbad Hx Hw").
  Qed.
End Validation.
