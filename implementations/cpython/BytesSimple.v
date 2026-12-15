From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceCounts ReleaseCounts
  BufferCode BufferGetFrame BufferRegistration BufferFillFrame BufferFillOwner
  BufferInstall BufferFillClients BufferValidFill BytesBufferCode BytesBuffer BytesHeap.
From SnakeEyes.Examples.BufferAccess Require Import Proof.

(* Addresses used in the verified, zero-flag acquisition path. *)
Record bytes_get_link := BytesGetLink {
  bytes_get_env : get_env;
  bytes_fill_env : fill_env;
  bytes_get : loc;
  bytes_fill : loc;
  bytes_size : loc;
  bytes_xinc : loc;
  bytes_inc : loc;
}.

Section Bytes.
  Context {E : Type}
    `{Countable Id, Countable T, !Infinite T, !objectsG Σ Id, !refinedcG Σ,
      !ghost_mapG Σ T (export_view Id Id)}.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable f : bytes_get_link.
  Variable fail : buffer_error -> object_heap Id -> E -> object_heap Id -> Prop.
  Variable finalize : Id -> option E -> object_heap Id -> object_heap Id -> Prop.

  Local Notation model := (bytes_model (T:=T) d fail (released outside finalize)).
  Local Notation fmt := (fill_fmt (bytes_fill_env f)).
  Local Notation payload := (format_runtime (bytes_state d ptr rest) fmt).
  Local Notation runtime := (bytes_runtime (T:=T) d γ κ ptr outside rest fmt).
  Local Notation receiver := (bytes_receiver d γ ptr).
  Local Notation auxiliary := (bytes_auxiliary (T:=T) d).
  Local Notation start := (bytes_start ptr).
  Local Notation ticket := (export_ticket γ κ).

  Definition bytes_get_code : iProp Σ :=
    (fntbl_entry (bytes_get f) (get_body (bytes_get_env f)) ∗
     fntbl_entry (get_type (bytes_get_env f)) BufferCode.impl_Py_TYPE ∗
     fntbl_entry (fn_loc (bytes_slot d)) (impl_bytes_buffer_getbuffer (bytes_fill f) (bytes_size f)) ∗
     fntbl_entry (bytes_size f) impl_Py_SIZE ∗
     fntbl_entry (bytes_fill f) (fill_body (bytes_fill_env f)) ∗
     fntbl_entry (fill_retain (bytes_fill_env f)) (impl__Py_XNewRef (bytes_xinc f)) ∗
     fntbl_entry (bytes_xinc f) (impl_Py_XINCREF (bytes_inc f)) ∗
     fntbl_entry (bytes_inc f) impl_Py_INCREF)%I.

  Local Definition simple_post h p x w v : iProp Σ :=
    (∃ out, ⌜val_to_Z v i32 = Some (encode_result (λ _, 0%Z) (-1) out).1⌝ ∗ receiver h x ∗
       acquisition_post model runtime view_space (view_fields ptr start auxiliary)
         ticket p x 0 w out)%I.

  Lemma wp_bytes_simple_slot p x w :
    bytes_get_code -∗ receiver (ptr x) x -∗ view_space p -∗ runtime w None -∗
    WP get_call (fn_loc (bytes_slot d)) (ptr x,p,i2v 0 i32) {{ r,
      ⌜is_Some (val_to_Z r i32)⌝ ∗ simple_post (ptr x) p x w r }}.
  Proof.
    iIntros "(_ & _ & Hslot & Hsize & Hfill & Hclone & Hxinc & Hinc) Hh Hp Hw".
    iDestruct (known_bytes with "Hh Hw") as %(_ & Hx & Hlive).
    iDestruct "Hh" as "[_ Hh]".
    iDestruct (open_bytes _ _ _ _ _ _ _ _ _ _ Hx Hlive with "Hw") as
      "((%Hn & #Hbounds & Htype & Hlen) & Hslots & Hclose)".
    iApply (wp_bytes_buffer_getbuffer _ _ _ _ _ (i2v 0 i32) 0 _ _ eq_refl with "Hslot Hsize Hbounds Hlen").
    iIntros (len Hlen) "Hlen".
    iPoseProof ("Hclose" with "[$Hbounds $Htype $Hlen] Hslots") as "Hw"; first done.
    destruct Hn as [Hnz Hn].
    iPoseProof (wp_valid_fill model runtime (counted_receiver γ ptr) (counted_owned γ ptr)
      start shareable_string (bytes_fill_env f) (bytes_fill f) p (ptr x) x len
      (i2v 1 i32) (i2v 0 i32) (bytes_count d x) true 0 (Some x) w
      Hlen eq_refl eq_refl eq_refl eq_refl
      with "Hfill [Hclone Hxinc Hinc] [] [Hh] Hp Hw") as "Hcall".
    { iApply (clone_counts with "Hclone Hxinc Hinc"). iApply counted_arguments. }
    { iApply (counted_byte_format γ κ ptr outside (bytes_state d ptr rest) (bytes_fill_env f)). }
    { by iFrame. }
    iApply wp_fupd. iApply (wp_wand with "Hcall").
    iIntros (r) "(%Hr & [_ Hh] & Hw & Hinit)". destruct Hr as [Hr Hgood].
    iMod (register_filled γ κ ptr start shareable_string outside payload
      with "Hinit Hw") as "[Hw Hactive]".
    iDestruct "Hactive" as (t) "[Hfields Hticket]". iModIntro.
    iSplit; first by iPureIntro; eexists.
    iExists (Returned (Issued t x (byte_buffer x (bytes_count d x) true 0))).
    iSplit; first done. iSplitL "Hh"; first by iFrame. iExists w. iFrame "Hw".
    iSplit.
    - iPureIntro. rewrite /acquire. split.
      + rewrite /bytes_model /= Hx. done.
      + apply byte_layout; first done. by discriminate.
    - iDestruct "Hfields" as "(#Hb & Hn & %Howner & Ho & Hb' & Hi & Hro & Hd & Haux)".
      by iFrame "Hticket Hb Hn Ho Hb' Hi Hro Hd Haux".
  Qed.

  Theorem wp_bytes_simple_get :
    bytes_get_code -∗ simple_get_api model runtime receiver ptr start auxiliary ticket (bytes_get f).
  Proof.
    iIntros "#Hcode !>" (h p x w) "Hh Hp Hw".
    iPoseProof "Hcode" as "(#Hapi & #Htype & _)".
    iDestruct (known_bytes with "Hh Hw") as %(-> & Hx & Hlive).
    have Hv : int_value (i2v 0 i32) 0 by done.
    iApply (wp_get_frame (bytes_get_env f) (bytes_get f) (ptr x) p (i2v 0 i32) 0
      (simple_post (ptr x) p x w) Hv with "Hapi").
    iIntros (frame Hl) "Hstack".
    iApply (wps_get_flags _ _ _ _ _ _ _ Hl Hv with "Hstack"). iIntros "Hstack".
    iPoseProof (bytes_loan _ _ _ _ _ _ _ _ _ _ false _ Hx Hlive with "Hw Hh") as "Hloan".
    iApply (wps_select_get _ _ _ _ _ _ _ _ _ Hl Hv with "Htype Hstack Hloan").
    iIntros "[Hh Hw]". by iApply (wp_bytes_simple_slot with "Hcode Hh Hp Hw").
  Qed.
End Bytes.
