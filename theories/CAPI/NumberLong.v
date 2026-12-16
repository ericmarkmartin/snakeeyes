From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Conversion Integral
  IndexedInteger IndexedResult IntegralMethods NumberLong.
Require SnakeEyes.Iris.NumberLong.
From SnakeEyes.CAPI Require Import Unary Reference ObjectCall Conversion.

Section Calls.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable p : integral_methods W O E.
  Variable other : O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation m := (indices p).
  Local Notation post := (conversion_post runtime receiver owned).

  Definition long_spec api := Iris.NumberLong.long_spec p other runtime receiver
    (object_binding owned (call_ptr api)).

  Theorem long_equiv api :
    long_spec api ⊣⊢ (□ ∀ q x w, receiver q x -∗ runtime w None -∗
      WP call_ptr api q {{ post q x (number_long p other x w) }})%I.
  Proof.
    symmetry. exact (object_call_equiv runtime receiver owned (call_ptr api) (number_long p other)).
  Qed.

  Lemma wp_long_known api q x w out after :
    effect_at (number_long p other x) w out after ->
    long_spec api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr api q {{ v, receiver q x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    rewrite long_equiv. iIntros (Hknown) "#Hapi Hq Hw".
    iApply (wp_wand with "(Hapi Hq Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hr) "Hr". by apply Hknown in Hr as [-> ->].
  Qed.

  Variable old : conversion_model W O E.

  Theorem long_refines api :
    exact_flags p -> acquired_payload m -> preserves_copy m ->
    (∀ x w, projects_long p other old x w) ->
    long_spec api -∗ conversion_spec old runtime receiver owned AsLong api.
  Proof.
    intros Hflag Ha Hcopy Hproj. rewrite conversion_spec_equiv.
    exact (Iris.NumberLong.project_long_spec p other runtime receiver old
      (object_binding owned (call_ptr api)) Hflag Ha Hcopy Hproj).
  Qed.

  (* A client can justify the old exact-integer interface just for this
     call. Other inputs can still use the more general parse protocol. *)
  Lemma wp_long_as api q x w :
    exact_flags p -> acquired_payload m -> preserves_copy m ->
    projects_long p other old x w ->
    long_spec api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr api q {{ post q x (convert_call old AsLong x w) }}.
  Proof.
    rewrite long_equiv. iIntros (Hflag Ha Hcopy Hproj) "#Hapi Hq Hw".
    iApply (wp_wand with "(Hapi Hq Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hr) "Hr". iExists out,after. iFrame.
    iPureIntro. exact (project_long p other old x w Hflag Ha Hcopy Hproj out after Hr).
  Qed.
End Calls.
