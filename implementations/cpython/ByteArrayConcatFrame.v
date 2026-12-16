From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary BufferAccess.
From SnakeEyes.CPython Require Import IndexedFrame ReserveCells ByteArrayConcatCode.
Require SnakeEyes.CPython.BufferCode SnakeEyes.CPython.ByteArrayNewCode.

Local Open Scope string_scope.

Record ac_symbols := ArrayConcatSymbols {
  ac_error : loc; ac_message : loc; ac_release : loc; ac_from : loc;
  ac_oom : loc; ac_get : loc; ac_type : loc; ac_copy : loc; ac_report : loc
}.

Definition ac_body e :=
  impl_PyByteArray_Concat (ac_error e) (ac_message e) (ac_release e)
    (ac_from e) (ac_oom e) (ac_get e) (ac_type e) (ac_copy e) (ac_report e).

Lemma ac_layout :
  struct_opaque_buffer = BufferCode.struct_opaque_buffer ∧
  layout_of struct_opaque_buffer = view_layout ∧
  struct_bytearrayobject = ByteArrayNewCode.struct_bytearrayobject ∧
  impl_Py_TYPE = ByteArrayNewCode.impl_Py_TYPE ∧
  offset_of (sl_members struct__typeobject) "tp_name" = Some 24%nat.
Proof.
  split; first by apply struct_layout_eq. split; first done.
  split; first by apply struct_layout_eq. done.
Qed.

Record ac_frame := ArrayConcatFrame {
  ac_a : loc; ac_b : loc; ac_result : loc; ac_va : loc; ac_vb : loc
}.

Definition ac_blocks e s :=
  indexed_blocks (ac_body e) "a" "b" (ac_a s) (ac_b s) [ac_result s; ac_va s; ac_vb s].

Ltac ac_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ac_post s Φ r :=
    (ac_a s ↦|void*| ∗ ac_b s ↦|void*| ∗ ac_result s ↦|void*| ∗
     view_space (ac_va s) ∗ view_space (ac_vb s) ∗ Φ r)%I.

  Lemma wp_ac_frame api e p q Φ :
    fntbl_entry api (ac_body e) -∗
    (∀ s, pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
      ac_result s ↦|void*| -∗ view_space (ac_va s) -∗ view_space (ac_vb s) -∗
      WPs Goto "#0" {{ ac_blocks e s, ac_post s Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_pair_frame (ac_body e) "a" "b" _ _ _ _ eq_refl eq_refl with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|c [|u [|v [|? ?]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hc & Hu & Hv & _)".
    iPoseProof ("Hbody" $! (ArrayConcatFrame a b c u v)
      with "[$Ha] [$Hb] Hc Hu Hv") as "Hdo"; [done|done|].
    iApply (wps_wand with "Hdo"). iIntros (r) "(Ha & Hb & Hc & Hu & Hv & Hpost)".
    rewrite /pair_post /indexed_locals /view_space /=. by iFrame.
  Qed.
End Frame.
