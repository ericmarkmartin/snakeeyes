From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary TwoArgs BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells ByteArrayConcatFrame BytesConcatCode.
Require SnakeEyes.CPython.ByteArrayConcatCode.

Local Open Scope string_scope.

Record bytes_concat_symbols := BytesConcatSymbols {
  bc_buffers : ac_symbols;
  bc_type : loc; bc_is : loc; bc_start : loc; bc_size : loc; bc_count : loc;
  bc_inc : loc; bc_dec : loc; bc_resize : loc; bc_concat : loc
}.

Definition bc_body e :=
  let b := bc_buffers e in
  impl_PyBytes_Concat (bc_type e) (ac_error b) (ac_message b) (ac_release b)
    (bc_start e) (bc_size e) (ac_oom b) (ac_get b) (bc_dec e) (bc_is e)
    (bc_count e) (ac_type b) (bc_resize e) (bc_concat e) (ac_copy b) (ac_report b).

Definition bc_copy_body e :=
  let b := bc_buffers e in
  impl_bytes_concat (bc_type e) (ac_error b) (ac_message b) (ac_release b)
    (bc_start e) (ac_from b) (ac_oom b) (ac_get b) (bc_is e) (ac_type b)
    (bc_inc e) (ac_copy b) (ac_report b).

Lemma bc_layout :
  struct_opaque_buffer = ByteArrayConcatCode.struct_opaque_buffer ∧
  struct__typeobject = ByteArrayConcatCode.struct__typeobject ∧
  impl_Py_TYPE = ByteArrayConcatCode.impl_Py_TYPE.
Proof. split; first by apply struct_layout_eq. split; first by apply struct_layout_eq. done. Qed.

(* CPython's three Py_CLEAR calls use disjoint temporary pairs. The
   Py_SETREF pair is used only after a non-in-place concatenation. *)
Record bc_pair := BCPair { bc_dst : loc; bc_old : loc }.

Record bc_frame := BCFrame {
  bc_left : loc; bc_right : loc; bc_null : bc_pair; bc_failed : bc_pair;
  bc_error : bc_pair; bc_set : bc_pair; bc_result : loc; bc_oldsize : loc; bc_view : loc
}.

Definition bc_blocks e s :=
  indexed_blocks (bc_body e) "pv" "w" (bc_left s) (bc_right s)
    [bc_old (bc_null s); bc_dst (bc_null s); bc_result s;
     bc_old (bc_failed s); bc_old (bc_set s); bc_oldsize s;
     bc_dst (bc_error s); bc_dst (bc_set s); bc_view s;
     bc_dst (bc_failed s); bc_old (bc_error s)].

Ltac bc_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition bc_temps t := (bc_dst t ↦|void*| ∗ bc_old t ↦|void*|)%I.

  Definition bc_locals s :=
    (bc_temps (bc_null s) ∗ bc_temps (bc_failed s) ∗ bc_temps (bc_error s) ∗
     bc_temps (bc_set s) ∗ bc_result s ↦|void*| ∗ bc_oldsize s ↦|it_layout i64| ∗
     view_space (bc_view s))%I.

  Definition bc_post s Φ r :=
    (bc_left s ↦|void*| ∗ bc_right s ↦|void*| ∗ bc_locals s ∗ Φ r)%I.

  Lemma wp_bc_frame api e pv q Φ :
    fntbl_entry api (bc_body e) -∗
    (∀ s, pointer_word (bc_left s) pv -∗ pointer_word (bc_right s) q -∗
      bc_locals s -∗ WPs Goto "#0" {{ bc_blocks e s, bc_post s Φ }}) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_pair_frame (bc_body e) "pv" "w" _ _ _ _ eq_refl eq_refl with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|u [|v [|c [|d [|f [|n [|g [|h [|z [|i [|j [|? ?]]]]]]]]]]]];
      try discriminate.
    set s := BCFrame a b (BCPair v u) (BCPair i d) (BCPair g j) (BCPair h f) c n z.
    iPoseProof ("Hbody" $! s with "[$Ha] [$Hb] [Hlocals]") as "Hdo"; [done|done| |].
    { rewrite /bc_locals /bc_temps /s /indexed_locals /view_space /=.
      iDestruct "Hlocals" as "(Hu & Hv & Hc & Hd & Hf & Hn & Hg & Hh & Hz & Hi & Hj & _)".
      by iFrame. }
    iApply (wps_wand with "Hdo"). iIntros (r) "(Ha & Hb & Hlocals & Hpost)".
    iDestruct "Hlocals" as "([Hv Hu] & [Hi Hd] & [Hg Hj] & [Hh Hf] & Hc & Hn & Hz)".
    rewrite /pair_post /indexed_locals /view_space /s /=. by iFrame.
  Qed.
End Frame.
