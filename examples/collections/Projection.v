From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Collections.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof.
From SnakeEyes.Runtime Require Import DictStorage DictFactory ProjectedList DictProjection.
From SnakeEyes.Examples.Collections Require Import Computed.

Section Clients.
  Context `{!refinedcG Σ, Countable Id}.
  Variable cfg : pool Id.
  Variable invoke : method Id.
  Variable runtime : dictionary_world Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation m := (model cfg invoke).
  Local Notation call := (wp_collect_at m runtime receiver owned).
  Local Notation project src what := (collect_spec m runtime receiver owned (Project src what)).
  Local Notation snapshot what w x :=
    (new_ref_result runtime owned (outcome cfg what w x) (final cfg what w x)).

  Lemma wp_storage what client api p x w rows :
    stored_entries w x = Some rows ->
    fntbl_entry client (collect_client (Project Dict what) api) -∗
    project Dict what api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ snapshot what w x v }}.
  Proof.
    intros Hentries.
    exact (call (Project Dict what) client api p x w _ _ (ex_intro _ rows Hentries)
      (storage_at cfg invoke what w x)).
  Qed.

  Lemma wp_exact what client api p x w :
    exact (factory cfg) w x = true ->
    fntbl_entry client (collect_client (Project Mapping what) api) -∗
    project Mapping what api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ snapshot what w x v }}.
  Proof.
    intros Hexact.
    exact (call (Project Mapping what) client api p x w _ _ I
      (mapping_at cfg invoke what w x Hexact)).
  Qed.

  Lemma wp_method what client api p x w out next :
    exact (factory cfg) w x = false ->
    effect_at (invoke what x) w out next ->
    (forall y, out = Returned y -> exact_array_at cfg Indexed.ListPayload next y = true) ->
    fntbl_entry client (collect_client (Project Mapping what) api) -∗
    project Mapping what api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ new_ref_result runtime owned out next v }}.
  Proof.
    intros Hcustom Hcall Hshape.
    exact (call (Project Mapping what) client api p x w _ _ I
      (callback_at cfg invoke what w x out next Hcustom Hcall Hshape)).
  Qed.

  Lemma wp_method_error what client api p x w e next :
    exact (factory cfg) w x = false ->
    effect_at (invoke what x) w (Raised e) next ->
    fntbl_entry client (collect_client (Project Mapping what) api) -∗
    project Mapping what api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime next (Some e) }}.
  Proof.
    intros Hcustom Hcall.
    exact (wp_method what client api p x w (Raised e) next Hcustom Hcall ltac:(discriminate)).
  Qed.
End Clients.
