From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch BufferLayout.
From SnakeEyes.CPython Require Import Fields ReserveFields ReserveCells UCS4Widen GCHeader
  ReferenceWrappers ObjectDropType ByteArrayNewCode ByteArrayNewFrame
  ByteArrayNewFinish ByteArrayNewAllocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record array_drop_env := ArrayDropEnv {
  ad_system : loc; ad_msg : loc; ad_set : loc; ad_print : loc;
  ad_mem : loc; ad_get : loc
}.

Definition array_drop_body e :=
  impl_bytearray_dealloc (ad_system e) (ad_msg e) (ad_print e)
    (ad_set e) (ad_mem e) (ad_get e).

Definition array_drop_blocks e := pointer_blocks (array_drop_body e) "self".

Section Drop.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  Definition array_free e p Q :=
    (∃ t free, fntbl_entry (ad_get e) impl_Py_TYPE ∗
      type_word p t ∗ free_slot t free ∗
      (type_word p t -∗ free_slot t free -∗ WP call_ptr free p {{ _, Q }}))%I.

  (* Py_TYPE and tp_free are read only after any earlier callbacks. *)
  Lemma wps_array_free e a p Q :
    pointer_word a p -∗ array_free e p Q -∗
    WPs Goto "#2" {{ array_drop_blocks e a, λ _, a ↦|void*| ∗ Q }}.
  Proof.
    iIntros "Ha (%t & %free & Hget & Hword & Hfree & Hcb)".
    iPoseProof (wp_Py_TYPE_word _ p t with "Hget") as "#Hread".
    array_new_jump.
    wps_bind. iApply wp_call_bind.
    iPoseProof (read_drop_type _ a with "Hread") as "#Htype".
    iPoseProof (read_field _ _ _ ObjectDropCode.struct__typeobject "tp_free" free
      ltac:(by eexists) with "Htype") as "#Hslot".
    iApply ("Hslot" with "[$Ha $Hword $Hfree]"). iIntros "[[Ha Hword] Hfree]". simpl.
    iPoseProof (read_cast with "[]") as "#Hcast"; first iApply (read_cursor a p).
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hcb Hword Hfree)"). iIntros (r) "HQ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. iFrame "HQ". by iApply forget_word.
  Qed.
End Drop.
