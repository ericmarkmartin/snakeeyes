From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata DecimalSurface DecimalChars
  Floating DoubleConversion FloatWords FloatToken FloatInput FloatText.
From SnakeEyes.CAPI Require Import Unary Reference Floating FloatText.
From SnakeEyes.Examples.Floating Require Import Code Proof.
Import ListNotations.

Section Client.
  Context `{!refinedcG Σ} {W O E D R : Type}.
  Variable m : float_input W O E D R.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation contract := (input_spec m runtime receiver owned).
  Local Notation q := (scalar m).
  Local Notation backend := (numbers q).
  Local Notation fp := (floats backend).

  Lemma wp_float_input client api :
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗ contract client.
  Proof.
    rewrite !input_equiv. iIntros "#Hfn #Hapi !>" (p x w) "Hx Hw".
    iApply (wp_forward_ptr with "Hfn"). by iApply ("Hapi" with "Hx Hw").
  Qed.

  Corollary wp_abstract_parse client api :
    stable q -> text_stable m -> buffer_values m -> covered m ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    parse_spec fp runtime receiver owned client.
  Proof.
    iIntros (Hfree Hd Hb Hcover) "Hfn Hapi".
    iApply (wp_parse with "Hfn"). by iApply (input_refines m runtime receiver owned api
      Hfree Hd Hb Hcover with "Hapi").
  Qed.

  Theorem wp_rejected client api p x w ascii s :
    shape (surface_of m w x) = Some (ascii,s) ->
    (In 0%Z s \/ ∀ d, ¬ spelling backend (digits ascii s) d) ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ∃ e after,
      ⌜read_float m x w (Raised e) after⌝ ∗ new_ref_result runtime owned (Raised e) after v }}.
  Proof.
    rewrite input_equiv. iIntros (Hk Hbad) "Hfn #Hapi Hx Hw".
    iApply (wp_forward_ptr with "Hfn").
    iApply (wp_wand with "(Hapi Hx Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hv". destruct out as [y|e].
    - destruct (complete m _ _ _ _ _ _ Hk Hstep) as [Hz [_ (d & Hd)]].
      by destruct Hbad as [Hbad|Hbad]; [apply Hz in Hbad|apply Hbad in Hd].
    - iExists e,after. by iFrame.
  Qed.

  (* A malformed exponent can trigger rendering or an earlier allocation
     failure. The lexical precondition alone rules out a returned root. *)
  Corollary wp_incomplete_exponent client api p x w :
    surface_of m w x = Binary [49;46;101;43]%Z ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ∃ e after,
      ⌜read_float m x w (Raised e) after⌝ ∗ new_ref_result runtime owned (Raised e) after v }}.
  Proof.
    intros Hk. apply (wp_rejected client api p x w true [49;46;101;43]%Z); first by rewrite Hk.
    right. by intros d [_ [_ [_ [Hend _]]]].
  Qed.

  Definition known_answer p x w d v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜read_float m x w out after⌝ ∗
      ⌜match out with Returned y => float_payload fp after y = Some d | Raised _ => True end⌝ ∗
      new_ref_result runtime owned out after v)%I.

  Lemma wp_known_input client api p x w ascii s d :
    stable q -> text_stable m -> shape (surface_of m w x) = Some (ascii,s) ->
    spelling backend (digits ascii s) d ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗ WP call_ptr client p {{ known_answer p x w d }}.
  Proof.
    rewrite input_equiv. iIntros (Hfree Hd Hk Hspell) "Hfn #Hapi Hx Hw".
    iApply (wp_forward_ptr with "Hfn").
    iApply (wp_wand with "(Hapi Hx Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hv". iExists out,after. iFrame. iSplit; first done.
    iPureIntro. destruct out as [y|e]; last done.
    exact (sized_known m _ _ _ _ _ _ _ Hfree Hd Hk Hspell Hstep).
  Qed.

  Corollary wp_negative_one client api p x w :
    stable q -> text_stable m -> surface_of m w x = Characters true [32;45;49;32]%Z ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗ WP call_ptr client p {{ known_answer p x w (minus_one fp) }}.
  Proof.
    intros Hfree Hd Hk. apply (wp_known_input client api p x w true [32;45;49;32]%Z);
      try done; first by rewrite Hk.
    exact (sentinel backend).
  Qed.

  Corollary wp_mixed_digits client api p x w :
    stable q -> text_stable m ->
    surface_of m w x = Characters false [8195;45;1636;95;65298;160]%Z ->
    fntbl_entry client (impl_client_float_parse api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ known_answer p x w (rounded backend [45;52;50]%Z) }}.
  Proof.
    intros Hfree Hd Hk.
    apply (wp_known_input client api p x w false [8195;45;1636;95;65298;160]%Z);
      try done; first by rewrite Hk.
    change (spelling backend [32;45;52;95;50;32]%Z (rounded backend [45;52;50]%Z)).
    split; first done. split; first (simpl; intuition discriminate). by repeat split.
  Qed.
End Client.
