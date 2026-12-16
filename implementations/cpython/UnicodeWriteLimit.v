From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import GCMalloc UnicodeWriteCode UnicodeCharCode UnicodeDataCode
  UnicodeModifiable UnicodeMaximum UnicodeWriteFrame UnicodeWriteGuard UnicodeWriteSlot.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition width_error c ch :=
  if decide (ch > class_limit c) then Some TooWide else None.

Section Check.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (P R : iProp Σ).

  Definition write_max_entries e links c :=
    (fntbl_entry (wr_max e) (impl_PyUnicode_MAX_CHAR_VALUE (wr_ascii e) (wr_kind e)) ∗
      fntbl_entry (wr_ascii e) impl_snakeeyes_unicode_ascii ∗ write_stores e links c)%I.

  (* Failed checks return all loans before the corresponding diagnostic.
     Only a successful check requires access to an array element. *)
  Definition write_finish e p c i ch P error Φ :=
    match error with
    | Some why => P -∗ write_report e why (Φ (i2v (-1) i32))
    | None => writable_cell p c i ∗
        (P -∗ written_cell p c i ch -∗ Φ (i2v 0 i32))
    end%I.

  Lemma wps_write_limit e links c a j x p iv cv i ch s flags len R Φ :
    write_layout a j x -> val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    write_class (wi_byte s) c ->
    write_args a j x p iv cv -∗ write_header p s flags len -∗ R -∗
    write_max_entries e links c -∗
    write_finish e p c i ch (write_header p s flags len ∗ R) (width_error c ch) Φ -∗
    WPs Goto "#3" {{ write_blocks e a j x, write_post a j x p iv cv Φ }}.
  Proof.
    iIntros (Hlayout Hi Hch Hclass) "(Ha & Hj & Hx & _)
      ((Hlo & Hhi & Hhash & Hstate & Htype) & Hflags & Hlen) HR
      (Hmax & Hascii & #Hstores) Hfinish".
    have [Ha [Hj Hx]] := Hlayout. have [_ [Hascii Hkind]] := Hclass.
    iPoseProof "Hstores" as "[#Hkind _]".
    write_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hx Hch with "Hx"). iIntros "Hx".
    iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (wp_PyUnicode_MAX_CHAR_VALUE _ _ _ _ _ c Hascii Hkind
      with "Hmax Hascii Hkind Hstate") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv Hstate]".
    iApply (wp_int_gt _ _ _ ch (class_limit c)); [done|done|]. iNext.
    iEval (rewrite /width_error) in "Hfinish". destruct (decide (ch > class_limit c)).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      write_jump. iApply wps_status_error. rewrite /AddrOf.
      iSpecialize ("Hfinish" with "[$Hlo $Hhi $Hhash $Hstate $Htype $Hflags $Hlen $HR]").
      iApply (wp_wand with "Hfinish"). iIntros (r) "Hout". by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      write_jump. iDestruct "Hfinish" as "[Hcell Hfinish]".
      iApply (wps_write_unit _ _ c _ _ _ _ _ _ _ _ _ _ Hlayout Hi Hch Hclass
        with "[$Ha $Hj $Hx] Hstores Hstate Hcell"); first lia.
      iIntros "Hstate Hcell".
      by iApply ("Hfinish" with "[$Hlo $Hhi $Hhash $Hstate $Htype $Hflags $Hlen $HR] Hcell").
  Qed.
End Check.
