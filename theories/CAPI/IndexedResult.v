From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral IndexedInteger
  BaseLiteral Conversion IndexedResult IndexedProjection.
Require SnakeEyes.Iris.IndexedResult.
From SnakeEyes.CAPI Require Import Unary Indexed Reference ObjectCall Conversion.

Section Calls.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation post := (conversion_post runtime receiver owned).

  Definition index_spec api := Iris.IndexedResult.index_spec m runtime receiver
    (object_binding owned (call_ptr api)).
  Definition spelling_spec api := Iris.IndexedResult.base_spec m f runtime receiver radix_value
    (object_binding owned (base_expr api)).

  Theorem index_equiv api :
    index_spec api ⊣⊢ (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ post p x (public_index m x w) }})%I.
  Proof.
    symmetry. exact (object_call_equiv runtime receiver owned (call_ptr api) (public_index m)).
  Qed.

  Theorem spelling_equiv api :
    spelling_spec api ⊣⊢ (□ ∀ p i b x w, ⌜radix_value i b⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_index api p i {{ post p x (to_base m f x b w) }})%I.
  Proof.
    iSplit; iIntros "#Hapi !>" (p i b x w Hi) "Hp Hw";
      iPoseProof ("Hapi" $! p i b x w with "[//] Hp Hw") as "H".
    - by iEval (rewrite -object_resources_equiv) in "H".
    - by rewrite -object_resources_equiv.
  Qed.

  Lemma wp_index_known api p x w out after :
    effect_at (public_index m x) w out after ->
    index_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    rewrite index_equiv. iIntros (Hknown) "#Hapi Hp Hw".
    iApply (wp_wand with "(Hapi Hp Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hr) "Hr". by apply Hknown in Hr as [-> ->].
  Qed.

  Lemma wp_spelling_known api p i b x w out after :
    radix_value i b -> effect_at (to_base m f x b) w out after ->
    spelling_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_index api p i {{ v, receiver p x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    rewrite spelling_equiv. iIntros (Hi Hknown) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! p i b x w with "[//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hr) "Hr". by apply Hknown in Hr as [-> ->].
  Qed.

  Variable old : conversion_model W O E.

  Theorem index_refines api :
    acquired_payload m -> preserves_copy m -> (∀ x w, projects_index m old x w) ->
    index_spec api -∗ conversion_spec old runtime receiver owned AsIndex api.
  Proof.
    intros Ha Hs Hproj. rewrite conversion_spec_equiv.
    exact (Iris.IndexedResult.project_index_spec m runtime receiver old
      (object_binding owned (call_ptr api)) Ha Hs Hproj).
  Qed.

  Theorem spelling_refines api :
    preserves_text m f -> (∀ x b w, projects_base m f old x b w) ->
    spelling_spec api -∗ base_spec old runtime receiver owned api.
  Proof.
    intros Hs Hproj. rewrite base_spec_equiv.
    exact (Iris.IndexedResult.project_base_spec m f runtime receiver radix_value old
      (object_binding owned (base_expr api)) Hs Hproj).
  Qed.
End Calls.
