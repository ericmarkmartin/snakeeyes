From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout BufferFormat.
From SnakeEyes.Iris Require Import Contract BufferLayout.
From SnakeEyes.CAPI Require Import Forward Unary Binary Indexed Stack Branch BufferLayout.
From SnakeEyes.Examples.BufferLayout Require Import Code.
Local Open Scope string_scope.

Local Notation py_buffer := struct___cerbty_unnamed_tag_835.

Lemma buffer_offsets p :
  ly_size py_buffer = 80%nat /\
  p at{py_buffer}ₗ "buf" = p /\ p at{py_buffer}ₗ "obj" = (p +ₗ 8) /\
  p at{py_buffer}ₗ "len" = (p +ₗ 16) /\ p at{py_buffer}ₗ "itemsize" = (p +ₗ 24) /\
  p at{py_buffer}ₗ "readonly" = (p +ₗ 32) /\ p at{py_buffer}ₗ "ndim" = (p +ₗ 36) /\
  p at{py_buffer}ₗ "format" = (p +ₗ 40) /\ p at{py_buffer}ₗ "shape" = (p +ₗ 48) /\
  p at{py_buffer}ₗ "strides" = (p +ₗ 56) /\ p at{py_buffer}ₗ "suboffsets" = (p +ₗ 64) /\
  p at{py_buffer}ₗ "internal" = (p +ₗ 72).
Proof. repeat split; change ((p +ₗ 0) = p); by rewrite shift_loc_0. Qed.

Section Layout.
  Context `{!refinedcG Σ}.

  Lemma wp_strides client api :
    fntbl_entry client (impl_client_strides api) -∗ strides_api api -∗ strides_api client.
  Proof.
    iIntros "#Hfn #Hapi" (frac). iIntros "!>" (nd p q size tag axes width order Hargs) "Hp Hq".
    destruct Hargs as (Hnd & Hsize & [Htag Horder] & Hallowed).
    iApply (wp_forward_void [("dims", IntOp i32); ("shape", PtrOp); ("strides", PtrOp);
       ("itemsize", IntOp i32); ("order", IntOp u8)] client api
       [nd;val_of_loc p;val_of_loc q;size;tag] with "Hfn").
    - check_forwarder.
    - unfold int_value in *. check_arguments.
    - iApply ("Hapi" $! frac nd p q size tag axes width order with "[] Hp Hq").
      iPureIntro. unfold order_value. tauto.
  Qed.

  Lemma wp_contiguous client api :
    fntbl_entry client (impl_client_contiguous api) -∗
    contiguous_api api -∗ contiguous_api client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p tag order base g Hok) "Hp".
    iApply (wp_forward_int u8 _ _ _ _ order _ (proj1 (proj1 Hok)) with "Hfn").
    iApply ("Hapi" $! p tag order base g with "[//] Hp").
  Qed.

  Lemma wp_pointer client api :
    fntbl_entry client (impl_client_pointer api) -∗ pointer_api api -∗ pointer_api client.
  Proof.
    iIntros "#Hfn #Hapi" (f k). iIntros "!>" (p q g base indices target Hidx) "Hp Hq Hpath".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! f k p q g base indices target with "[//] Hp Hq Hpath").
  Qed.

  Theorem wp_read client api p q g base indices target (b : byte) f k frac :
    valid_indices (max_int ssize_t) g indices ->
    fntbl_entry client (impl_client_read api) -∗ pointer_api api -∗
    geometry_fields p base g -∗ numbers f q indices -∗ walk k base (moves g indices) target -∗
    target ↦{frac} [MByte b None] -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v u8 = Some (byte_val b)⌝ ∗ geometry_fields p base g ∗ numbers f q indices ∗
      walk k base (moves g indices) target ∗ target ↦{frac} [MByte b None] }}.
  Proof.
    iIntros (Hidx) "Hfn #Hapi Hp Hq Hpath Hbyte".
    iPoseProof ("Hapi" $! f k p q g base indices target with "[//] Hp Hq Hpath") as "Hcall".
    iApply (wp_pair with "Hfn"). iIntros (a c blocks Ha Hc) "Ha Hc".
    rewrite /subst_stmt /subst_l /subst /LValue /=.
    wps_bind. wp_bind. iApply wp_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "(%He & Hp & Hq & Hpath)". subst r.
    iApply (wp_cast_loc _ _ target); first done. iNext.
    iApply (wp_deref with "Hbyte"); [by right|exact Hv|by apply has_layout_loc_1|done|].
    iNext. iIntros (st) "Hbyte".
    have Hread : val_to_Z [MByte b None] u8 = Some (byte_val b) by done.
    rewrite (mem_cast_id_int _ _ _ Hread). iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hc"; first by iApply (forget_pointer with "Hc").
    by iFrame.
  Qed.

  (* The first row starts at base. A negative row stride takes us
     back to the preceding row, then column two advances two bytes. *)
  Local Notation reversed := (Geometry 12 1 2 (Some [3;4]) (Some [-4;1]) None).

  Corollary wp_reversed client api p q base (b : byte) f frac :
    fntbl_entry client (impl_client_read api) -∗ pointer_api api -∗
    geometry_fields p base reversed -∗ numbers f q [1;2] -∗
    loc_in_bounds base 0 -∗ loc_in_bounds (base +ₗ -4) 0 -∗
    loc_in_bounds (base +ₗ -2) 0 -∗ (base +ₗ -2) ↦{frac} [MByte b None] -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v u8 = Some (byte_val b)⌝ ∗ geometry_fields p base reversed ∗
      numbers f q [1;2] ∗ (base +ₗ -2) ↦{frac} [MByte b None] }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq #Hstart #Hrow #Hend Hb".
    iPoseProof (wp_read client api p q reversed base [1;2] (base +ₗ -2) b f 1 frac
      with "Hfn Hapi Hp Hq [] Hb") as "Hread".
    - unfold valid_indices, valid_geometry. simpl. repeat split; try done.
      + constructor; [done|constructor; [done|constructor]].
      + right. by eexists.
      + constructor; [done|constructor; [done|constructor]].
      + constructor; [done|constructor; [done|constructor]].
    - simpl. rewrite shift_loc_assoc. by iFrame "#".
    - iApply (wp_wand with "Hread"). iIntros (v) "($ & $ & $ & _ & $)".
  Qed.

  Lemma wp_format_size {W O E} (m : format_model W O E) runtime client api :
    fntbl_entry client (impl_client_format_size api) -∗
    format_api m runtime api -∗ format_api m runtime client.
  Proof.
    iIntros "#Hfn #Hapi" (frac). iIntros "!>" (p fmt w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" $! frac with "Hp Hw").
  Qed.
End Layout.
