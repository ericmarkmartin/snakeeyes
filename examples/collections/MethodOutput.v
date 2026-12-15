From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Collections
  IteratorAcquisition ListConversion MappingOutput.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof Computed.

Section Calls.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable conv : list_conversion W O E.
  Variable methods : mapping_methods W O E.
  Variable base : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable what : projection.
  Local Notation m := (MappingOutput.model conv methods base).
  Local Notation op := (Project Mapping what).
  Local Notation plain := (exact_array base ListPayload).
  Local Notation method := (call_method methods what).
  Local Notation explain := (explain_method methods what).
  Local Notation checked x := (checked_get (first_iter conv) (is_type_error conv) (explain x)).
  Local Notation drop := (drop_ref conv).

  Lemma wp_method client api h x w out after :
    exact_dict base w x = false ->
    effect_at (invoke conv methods plain what x) w out after ->
    (forall y, out = Returned y -> plain after y = true) ->
    fntbl_entry client (collect_client op api) -∗
    collect_spec m runtime receiver owned op api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v, receiver h x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    intros Hother Hrun Hshape.
    exact (wp_collect_at m runtime receiver owned op client api h x w out after I
      (override_at conv methods base _ _ _ _ _ Hother Hrun Hshape)).
  Qed.

  Lemma wp_method_list client api h x w raw mid :
    exact_dict base w x = false ->
    effect_at (method x) w (Returned raw) mid -> plain mid raw = true ->
    fntbl_entry client (collect_client op api) -∗
    collect_spec m runtime receiver owned op api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v, receiver h x ∗ new_ref_result runtime owned (Returned raw) mid v }}.
  Proof.
    intros Hother Hmethod Hplain.
    apply wp_method; first done.
    - exact (method_list conv methods plain _ _ _ _ _ Hmethod Hplain).
    - by intros y [= <-].
  Qed.

  (* The diagnostic sees the method's raw result. The release runs
     with the exception selected by the acquisition filter. *)
  Lemma wp_method_get_error client api h x w raw mid e last after :
    exact_dict base w x = false ->
    effect_at (method x) w (Returned raw) mid -> plain mid raw = false ->
    effect_at (checked x raw) mid (Raised e) last ->
    (forall next, drop raw (Some e) last next <-> next = after) ->
    fntbl_entry client (collect_client op api) -∗
    collect_spec m runtime receiver owned op api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v, receiver h x ∗ new_ref_result runtime owned (Raised e) after v }}.
  Proof.
    intros Hother Hmethod Hplain Hget Hrelease.
    apply wp_method; first done; last by intros y Hbad; discriminate.
    apply (method_other _ _ _ _ _ _ _ _ _ _ Hmethod Hplain).
    apply acquisition_error_at. exact (cleanup_at _ _ _ _ _ _ _ Hget Hrelease).
  Qed.

  (* List construction starts in the world left by dropping the raw
     result. Errors raised by that construction bypass the filter. *)
  Lemma wp_method_iterable client api h x w raw mid it ready begin out last after :
    exact_dict base w x = false ->
    effect_at (method x) w (Returned raw) mid -> plain mid raw = false ->
    effect_at (first_iter conv raw) mid (Returned it) ready ->
    (forall next, drop raw None ready next <-> next = begin) ->
    effect_at (list_from conv it) begin out last ->
    (forall next, drop it (pending out) last next <-> next = after) ->
    (forall y, out = Returned y -> plain after y = true) ->
    fntbl_entry client (collect_client op api) -∗
    collect_spec m runtime receiver owned op api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v, receiver h x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    intros Hother Hmethod Hplain Hget Hraw Hlist Hdrop Hshape.
    apply wp_method; first done; last done.
    apply (method_other _ _ _ _ _ _ _ _ _ _ Hmethod Hplain).
    apply (convert_at _ _ _ _ _ it begin _ last); [|done|done].
    apply (handoff_at _ _ _ _ _ _ ready); last done. by apply checked_at.
  Qed.
End Calls.
