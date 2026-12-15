From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Sequence
  IteratorAcquisition ListConversion FastInput.
From SnakeEyes.CAPI Require Import Binary CString Reference Sequence.
From SnakeEyes.Examples.Sequence Require Import Code Proof.

Section Calls.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable conv : list_conversion W O E.
  Variable base : sequence_ops W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation m := (FastInput.model conv base).
  Local Notation plain := (exact base ListPayload).
  Local Notation get := (first_iter conv).
  Local Notation service := (fast_spec m runtime receiver owned).

  Lemma wp_fast_at client api p q x msg w out after :
    effect_at (fast m x msg) w out after ->
    fntbl_entry client (impl_client_fast api) -∗ service api -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, cstring q msg ∗ receiver p x ∗
      new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hcall) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_fast_client m runtime receiver owned client api p q x msg w
      with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r last Hstep) "H". by apply Hcall in Hstep as [-> ->].
  Qed.

  Lemma wp_fast_replace client api p q x msg w e mid err after :
    fast_input base w x = false ->
    effect_at (get x) w (Raised e) mid -> is_type_error conv e = true ->
    (forall reason last, replace_error base msg e mid reason last <->
      reason = err /\ last = after) ->
    fntbl_entry client (impl_client_fast api) -∗ service api -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, cstring q msg ∗ receiver p x ∗
      new_ref_result runtime owned (Raised err) after v }}.
  Proof.
    intros Hslow Hget Hmatch Hreplace. apply wp_fast_at. apply slow_at; first done;
      last by intros y Hbad; discriminate.
    apply acquisition_error_at. exact (replaced_at get (is_type_error conv)
      (explain base msg) x w e mid err after Hget Hmatch Hreplace).
  Qed.

  Lemma wp_fast_preserve client api p q x msg w e after :
    fast_input base w x = false ->
    effect_at (get x) w (Raised e) after -> is_type_error conv e = false ->
    fntbl_entry client (impl_client_fast api) -∗ service api -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, cstring q msg ∗ receiver p x ∗
      new_ref_result runtime owned (Raised e) after v }}.
  Proof.
    intros Hslow Hget Hmiss. apply wp_fast_at. apply slow_at; first done;
      last by intros y Hbad; discriminate.
    apply acquisition_error_at. exact (preserved_at get (is_type_error conv)
      (explain base msg) x w e after Hget Hmiss).
  Qed.

  Lemma wp_fast_iterator client api p q x msg w it mid out last after :
    fast_input base w x = false ->
    effect_at (get x) w (Returned it) mid ->
    effect_at (list_from conv it) mid out last ->
    (forall next, drop_ref conv it (pending out) last next <-> next = after) ->
    (forall y, out = Returned y -> plain after y = true) ->
    fntbl_entry client (impl_client_fast api) -∗ service api -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, cstring q msg ∗ receiver p x ∗
      new_ref_result runtime owned out after v }}.
  Proof.
    intros Hslow Hget Hlist Hdrop Hshape. apply wp_fast_at. apply slow_at;
      first done; last done.
    apply (convert_at _ _ _ _ _ it mid _ last); [|done|done].
    exact (checked_at get (is_type_error conv) (explain base msg) x w it mid Hget).
  Qed.
End Calls.
