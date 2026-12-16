From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult Objects
  Floating ComplexMethods ComplexAccess ComplexTrace ComplexGraph ComplexCases.
From SnakeEyes.Iris Require Import Contract Ownership GraphEdit GraphExecution ComplexGraph.

Section Execution.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).

  Lemma execute_part imag x w out after :
    effect_at (access profile imag x) w out after ->
    hold x -∗ current w None ==∗ hold x ∗ current after (pending out).
  Proof.
    iIntros (Hstep) "Hx Hw".
    iApply (execute_scalar current hold (entry γ η imag) (access profile imag)
      x w out after (public_real γ η imag) Hstep with "[] Hx Hw").
    iApply public_spec.
  Qed.

  Theorem run_first k imag :
    hold receiver -∗ current (start k) None ==∗ hold receiver ∗
      current (final k) (pending (reply imag k)).
  Proof. iApply (execute_part imag _ _ _ _ (component_call k imag)). Qed.

  Theorem run_separate k z :
    outcome k = Returned z ->
    hold receiver -∗ current (start k) None ==∗
    hold receiver ∗ current (second_scene (final k)) None.
  Proof.
    iIntros (Hok) "Hx Hw".
    iMod (run_first k false with "Hx Hw") as "[Hx Hw]".
    iEval (rewrite /reply Hok) in "Hw".
    iApply (execute_part true receiver (final k) _ _
      (chosen profile true _ _ _ _ (second_call (final k) (successful_edit k z Hok)))
      with "Hx Hw").
  Qed.

  (* The native payload remains readable in a strict subclass even
     with an inherited conversion method that would itself have effects. *)
  Theorem run_subclass w imag :
    hold subclass -∗ current w None -∗ run (entry γ η imag) subclass
      (λ out, ⌜out = Returned (component imag provisional)⌝ ∗ hold subclass ∗ current w None)%I.
  Proof.
    iIntros "Hx Hw". iPoseProof (public_spec γ η imag) as "#Hapi".
    iApply (run_wand with "(Hapi [Hx] Hw)"); first by iFrame.
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[[_ Hx] Hw]".
    apply (direct profile imag subclass w provisional eq_refl) in Hstep as [-> ->].
    by iFrame.
  Qed.
End Execution.

Section Fresh.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation current γ η := (edit_state γ heap η).

  Lemma bootstrap w :
    ⊢ |==> ∃ γ η, root γ receiver ∗ current γ η w None.
  Proof. apply bootstrap_edit; [apply snapshot_closed | apply constants_live; by left]. Qed.

  Theorem first_execution k imag :
    ⊢ |==> ∃ γ η, root γ receiver ∗ current γ η (final k) (pending (reply imag k)).
  Proof.
    iMod (bootstrap (start k)) as (γ η) "[Hx Hw]".
    iMod (run_first γ η k imag with "Hx Hw") as "H". by iExists γ,η.
  Qed.

  Theorem separate_execution k z :
    outcome k = Returned z ->
    ⊢ |==> ∃ γ η, root γ receiver ∗ current γ η (second_scene (final k)) None.
  Proof.
    iIntros (Hok). iMod (bootstrap (start k)) as (γ η) "[Hx Hw]".
    iMod (run_separate γ η k z Hok with "Hx Hw") as "H". by iExists γ,η.
  Qed.
End Fresh.
