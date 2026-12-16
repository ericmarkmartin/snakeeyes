From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import BufferMethods BufferGetFrame BufferSelected
  ByteArrayViewCode ByteArrayGetFrame ByteArrayHeap ByteArrayRuntime ByteArrayAcquire
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatBuffer ByteArrayConcatPair
  ByteArrayConcatKnown ByteArrayConcatExport ByteArrayConcatSlot.
From SnakeEyes.Examples.StringMutation Require Import Code RewriteSlot.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Proxy.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Local Notation state := (ac_state d γ κ ptr outside f).
  Local Notation receiver := (array_receiver d γ ptr).
  Local Notation exported := (ac_export d γ κ ptr).
  Local Notation bytes := (ac_bytes d).

  (* Both nested acquisitions resolve to the same PyObject_GetBuffer.
     No registration or release slot is needed on the proxy itself. *)
  Definition ac_proxy e proxy h :=
    (∃ t table slot view,
      buffer_entry proxy t table "bf_getbuffer" (Some slot) ∗ proxy_target proxy h ∗
      fntbl_entry (fn_loc slot) (impl_client_rewrite_buffer view (ac_get e)) ∗
      fntbl_entry view (impl_PyByteArray_AsString (ba_start (ag_slot f))))%I.

  Theorem wp_ac_proxy e proxy h x p old xs w :
    ac_buffer_code d f e -∗ ac_proxy e proxy h -∗ receiver h x -∗ state w -∗
    bytes x 1 (old :: xs) -∗ ac_unused p -∗
    WP get_call (ac_get e) (proxy,p,i2v 0 i32) {{ r,
      ⌜int_value r 0⌝ ∗ ac_proxy e proxy h ∗ receiver h x ∗ state w ∗
      exported p x ∗ bytes x 1 (rewritten :: xs) }}.
  Proof.
    iIntros "#Hcode Hproxy Hh Hw Hbytes Hp".
    iDestruct "Hproxy" as (t table slot view) "(Hentry & Htarget & #Hslot & #Hview)".
    iPoseProof "Hcode" as "(%Hapi & (_ & #Hget & #Htype & _) & _)".
    iEval (rewrite -Hapi) in "Hget".
    iApply (wp_get_selected (ag_get f) _ proxy p (i2v 0 i32) 0 slot
      (buffer_entry proxy t table "bf_getbuffer" (Some slot)) _ eq_refl eq_refl
      with "Hget Htype [Hentry]").
    { iExists t, table. iFrame. by iIntros "$". }
    iIntros "Hentry".
    iPoseProof (wp_ac_rewrite_slot with "Hslot Hview Hcode Htarget Hh Hw Hbytes Hp") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r)
      "(Htarget & %Hr & Hh & Hw & Hexport & Hbytes)".
    iSplit; first by iPureIntro; exists 0. iSplit; first done.
    iFrame "Hh Hw Hexport Hbytes". iExists t, table, slot, view. by iFrame "Hentry Htarget Hslot Hview".
  Qed.
End Proxy.
