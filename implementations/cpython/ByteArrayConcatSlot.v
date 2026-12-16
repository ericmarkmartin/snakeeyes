From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ASCIIMask BytesViewRow ByteArrayViewCode ByteArrayView
  ByteArrayGetFrame ByteArrayHeap ByteArrayRuntime ByteArrayAcquire ByteArrayConcatFrame
  ByteArrayConcatLength ByteArrayConcatBuffer ByteArrayConcatPair ByteArrayConcatKnown
  ByteArrayConcatExport.
From SnakeEyes.Examples.StringMutation Require Import Code RewriteSlot Proof.

Local Open Scope Z_scope.

Section Slot.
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

  Lemma wp_ac_target_view api h x w :
    array_get_code d f -∗ fntbl_entry api (impl_PyByteArray_AsString (ba_start (ag_slot f))) -∗
    receiver h x -∗ state w -∗
    WP call_ptr api h {{ r, ⌜r = val_of_loc (array_address d x)⌝ ∗ receiver h x ∗ state w }}.
  Proof.
    iIntros "(%Hempty & _ & _ & _ & Hget & Hsize & _) Hapi Hh Hw".
    iDestruct (known_array with "Hh Hw") as %(-> & Hx & Hlive).
    iDestruct (open_array _ _ _ _ _ _ _ _ _ _ Hx Hlive with "Hw")
      as "((%Hbounds & Hobj & Hlen & (%q & Hroute)) & Hslots & Hrestore)".
    iPoseProof (wp_Py_SIZE_word _ (ptr x) (array_length d x) with "Hsize") as "#Hread".
    iPoseProof (read_PyByteArray_AsString _ _ _ _ _ q _ (array_address d x)
      with "Hapi Hget Hread") as "#Hview".
    iEval (rewrite -Hempty) in "Hroute".
    iApply ("Hview" with "[$Hlen $Hroute]"). iIntros "[Hlen Hroute]".
    iFrame "Hh". iSplit; first done. iApply ("Hrestore" with "[Hobj Hlen Hroute] Hslots").
    iFrame "Hobj Hlen". iSplit; first done. iExists q. by rewrite -Hempty.
  Qed.

  Lemma wp_ac_forward e h x p w :
    ac_buffer_code d f e -∗ receiver h x -∗ state w -∗ ac_unused p -∗
    WP get_call (ac_get e) (h,p,i2v 0 i32) {{ r, ⌜int_value r 0⌝ ∗
      receiver h x ∗ state w ∗ exported p x }}.
  Proof.
    iIntros "Hcode Hh Hw Hp".
    iPoseProof (ac_buffer_get d γ κ ptr outside _ f e h p x w
      (receiver h x ∗ state w ∗ exported p x)%I False%I
      with "Hcode Hh Hw Hp []") as "Hcall"; first by iIntros "$ $ $".
    iApply (wp_wand with "Hcall"). iIntros (r) "(%n & %Hv & Hpost)".
    case_bool_decide as Hn; first done. have Hzero : n = 0 by naive_solver. subst n. by iFrame.
  Qed.

  (* The forwarding slot returns a view on the original target. The
     proxy itself is never installed as a buffer owner. *)
  Theorem wp_ac_rewrite_slot api view e proxy h x p old xs w :
    fntbl_entry api (impl_client_rewrite_buffer view (ac_get e)) -∗
    fntbl_entry view (impl_PyByteArray_AsString (ba_start (ag_slot f))) -∗
    ac_buffer_code d f e -∗ proxy_target proxy h -∗ receiver h x -∗ state w -∗
    bytes x 1 (old :: xs) -∗ ac_unused p -∗
    WP get_call api (proxy,p,i2v 0 i32) {{ r,
      proxy_target proxy h ∗ ⌜int_value r 0⌝ ∗ receiver h x ∗ state w ∗
      exported p x ∗ bytes x 1 (rewritten :: xs) }}.
  Proof.
    iIntros "Hslot Hview #Hcode Htarget Hh Hw Hbytes Hp".
    iPoseProof "Hcode" as "(_ & #Hget & _)".
    iApply (wp_client_rewrite_buffer _ _ _ _ _ _ (i2v 0 i32) 0 (array_address d x) old (scan_bytes xs)
      _ eq_refl with "Hslot Htarget").
    iPoseProof (wp_ac_target_view with "Hget Hview Hh Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Hh & Hw)".
    iSplit; first done. iSplitL "Hbytes"; first done. iIntros "Hbytes".
    iPoseProof (wp_ac_forward with "Hcode Hh Hw Hp") as "Hforward".
    iApply (wp_wand with "Hforward"). iIntros (r) "(%Hr & Hh & Hw & Hexport)".
    iFrame "Hh Hw Hexport". by iSplit.
  Qed.
End Slot.
