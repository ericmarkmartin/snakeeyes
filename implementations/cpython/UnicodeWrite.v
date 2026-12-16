From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import TruthDispatch SequenceCheck IndexBounds UnicodeWriteFrame
  UnicodeWriteGuard UnicodeWriteLimit UnicodeWriteSlot UnicodeModifiable.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition modify_error m s c ch :=
  if modifiable m s then width_error c ch else Some NotWritable.

Definition write_problem m s flags len c i ch :=
  if write_rejected flags (wi_byte s) then Some NotCompact else
  if in_range i len then modify_error m s c ch else Some InvalidIndex.

Section Write.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (R : iProp Σ).

  Definition write_entries e m links api c :=
    (fntbl_entry api (write_body e) ∗ write_checks e ∗
      fntbl_entry (wr_check e) (modify_check e) ∗
      modify_entries m (wr_modify e) ∗ write_max_entries e links c)%I.

  Definition write_type_checks m s flags R :=
    (valid_pointer (type_flags (wi_type s) flags ∗ R) (wi_type s) ∗
      valid_pointer (type_flags (wi_type s) flags ∗ R) (mo_base m))%I.

  Lemma wps_write_enabled e m links a j x p iv cv i ch s flags len R c Φ :
    write_layout a j x -> val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    write_class (wi_byte s) c ->
    write_args a j x p iv cv -∗ write_header p s flags len -∗ R -∗
    fntbl_entry (wr_check e) (modify_check e) -∗
    modify_entries m (wr_modify e) -∗ write_max_entries e links c -∗
    write_type_checks m s flags R -∗
    write_finish e p c i ch (write_header p s flags len ∗ R) (modify_error m s c ch) Φ -∗
    WPs Goto "#2" {{ write_blocks e a j x, write_post a j x p iv cv Φ }}.
  Proof.
    iIntros (Hlayout Hi Hch Hclass) "(Ha & Hj & Hx & _) (Hfields & Hflags & Hlen) HR
      Hcheck Hmodify Hmax [Ht Hbase] Hfinish".
    iPoseProof (read_unicode_modifiable _ _ p s with "Hmodify Ht Hbase") as "#Hread".
    write_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ (proj1 Hlayout) with "Ha"). iIntros "Ha".
    iApply (wp_unicode_check_modifiable e p with "Hcheck Hread [$Hfields $Hflags $HR]").
    iIntros "(Hfields & Hflags & HR)". iEval (rewrite /modify_error) in "Hfinish".
    destruct (modifiable m s).
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. write_jump.
      by iApply (wps_write_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlayout Hi Hch Hclass
        with "[$Ha $Hj $Hx] [$Hfields $Hflags $Hlen] HR Hmax Hfinish").
    - iSpecialize ("Hfinish" with "[$Hfields $Hflags $Hlen $HR]").
      iApply (wp_wand with "Hfinish"). iIntros (v) "Hout".
      iApply (wps_if _ _ _ _ _ _ _ (-1)); first done.
      write_jump. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
      iNext. iApply wps_return. by iFrame.
  Qed.

  (* Only an accepted layout at a valid index reaches the exact-type
     operation. No writable cell is required for any rejected call. *)
  Definition write_access e m p s flags len R c i ch Φ :=
    (⌜0 ≤ len⌝ ∗ write_header p s flags len ∗ R ∗
      (if write_rejected flags (wi_byte s) then emp else
         if in_range i len then ⌜write_class (wi_byte s) c⌝ ∗ write_type_checks m s flags R
         else emp) ∗
      write_finish e p c i ch (write_header p s flags len ∗ R)
        (write_problem m s flags len c i ch) Φ)%I.

  Theorem wp_PyUnicode_WriteChar e m links api p iv cv i ch s flags len R c Φ :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    write_entries e m links api c -∗ write_access e m p s flags len R c i ch Φ -∗
    WP unicode_write api p iv cv {{ Φ }}.
  Proof.
    iIntros (Hi Hch) "(Hfn & Hchecks & Hcheck & Hmodify & Hmax)
      (%Hlen & Hheader & HR & Hguard & Hfinish)".
    iApply (wp_write_checked _ _ _ _ _ _ _ _ _ _ _ Hi Hch Hlen with "Hfn Hchecks Hheader").
    iIntros (a j x Hlayout) "Hargs Hheader". rewrite /write_start.
    iEval (rewrite /write_problem) in "Hfinish".
    destruct (write_rejected flags (wi_byte s)).
    - write_jump. iApply wps_status_error.
      iSpecialize ("Hfinish" with "[$Hheader $HR]").
      iApply (wp_wand with "Hfinish"). iIntros (v) "Hout". by iFrame.
    - destruct (in_range i len).
      + iDestruct "Hguard" as "[%Hclass Hguard]".
        by iApply (wps_write_enabled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlayout Hi Hch Hclass
          with "Hargs Hheader HR Hcheck Hmodify Hmax Hguard Hfinish").
      + write_jump. iApply wps_status_error. rewrite /AddrOf.
        iSpecialize ("Hfinish" with "[$Hheader $HR]").
        iApply (wp_wand with "Hfinish"). iIntros (v) "Hout". by iFrame.
  Qed.
End Write.
