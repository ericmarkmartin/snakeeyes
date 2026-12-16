From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen LongWord TruthOps
  ShortCircuit UnicodeState UnicodeFlags UnicodeResizeGuard UnicodeMoveFrame
  UnicodeInplaceSlot UnicodeDropFrame.
Require SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Data.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ) (Ψ : val -> iProp Σ).

  Definition ud_release_data e p R :=
    (∃ d, uin_slot p d ∗ wp_if_precond d ∗
       (uin_slot p d -∗ if bool_decide (d ≠ NULL_loc)
        then WP call_ptr (um_free e) d {{ _, R }} else R))%I.

  (* Compact strings have no data.any slot and can end before its
     offset. For an indirect object this pointer can still be NULL
     if allocation failed partway through construction. *)
  Lemma wps_ud_layout e r u f p bits (compact : bool) P R Ψ :
    flag_bit bits 5 = bool_to_Z compact ->
    fntbl_entry (ur_is_compact (um_resize e)) UnicodeDataCode.impl_snakeeyes_unicode_compact -∗
    state_access p bits P -∗ pointer_word (ud_arg f) p -∗ P -∗
    (P -∗ if compact then R else ud_release_data e p R) -∗
    (pointer_word (ud_arg f) p -∗ R -∗ WPs Goto "#4" {{ ud_blocks e r u f, Ψ }}) -∗
    WPs Goto "#3" {{ ud_blocks e r u f, Ψ }}.
  Proof.
    iIntros (Hbit) "#Hcompact #Hstate Ha HP Hdrop Hnext".
    ud_jump. wps_bind. iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
    iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cast with "[]") as "#Harg"; first iApply (read_cursor (ud_arg f) p).
    iApply ("Harg" with "Ha"). iIntros "Ha".
    iPoseProof (wp_snakeeyes_unicode_compact_from with "Hstate Hcompact HP") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (b) "[%Hb HP]". rewrite Hbit in Hb.
    iApply (wp_int_eq (i2v 0 u32) _ u32 0 _ _ ltac:(done) Hb). iNext.
    iSpecialize ("Hdrop" with "HP"). destruct compact.
    - iApply wp_and_false. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      ud_jump. by iApply ("Hnext" with "Ha Hdrop").
    - iDestruct "Hdrop" as "(%d & Hslot & Hvalid & Hfree)".
      iApply wp_and_true. iApply wp_left_operand.
      iPoseProof (read_uin_slot (ud_arg f) p d) as "#Hread".
      iApply ("Hread" with "[$Ha $Hslot]"). iIntros "[Ha Hslot]".
      iApply (wp_not_null with "Hvalid"). case_bool_decide.
      + iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. ud_jump.
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply ("Hread" with "[$Ha $Hslot]"). iIntros "[Ha Hslot]".
        iApply (wp_wand with "(Hfree Hslot)"). iIntros (v) "HR".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        by iApply ("Hnext" with "Ha HR").
      + iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. ud_jump.
        by iApply ("Hnext" with "Ha (Hfree Hslot)").
  Qed.
End Data.
