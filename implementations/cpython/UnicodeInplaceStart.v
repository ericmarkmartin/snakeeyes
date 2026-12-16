From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells TruthOps Probe UnicodeUnit
  UnicodeJoinProbe UnicodeAppendWidths UnicodeResizeEntry UnicodeMoveFrame UnicodeMoveGuard
  UnicodeInplaceFrame UnicodeInplaceSlot UnicodeInplaceMath.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Start.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Definition uin_failure e Φ := um_nomemory e (Φ (i2v (-1) i32)).

  Lemma wps_uin_failure e s p n Φ :
    uin_saved s p n -∗ uin_failure e Φ -∗
    WPs (expr: Call (Val (um_error e)) [@{expr}]; Return ur_fail)
      {{ uin_blocks e s, uin_post s Φ }}.
  Proof.
    iIntros "Hs Herr". wps_bind. iApply (wp_wand with "Herr"). iIntros (v) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_ur_fail. by iApply (uin_finish with "Hs Hout").
  Qed.

  Definition uin_measured s p n d width shared :=
    (uin_args s p n ∗ uin_size s ↦|it_layout i64| ∗
      integer_field (uin_width s) i64 (unit_kind width) ∗
      integer_field (uin_share s) i32 (bool_to_Z shared) ∗ pointer_word (uin_data s) d)%I.

  (* Capture both the old data address and the sharing decision
     before checking the byte bound or invoking the allocator. *)
  Lemma wps_uin_start e s p n d width shared P Φ :
    uj_value P (call_ptr (um_kind e) p) i32 (unit_kind width) -∗
    reads_flag (uin_slot p d ∗ P) (call_ptr (um_share e) p) shared -∗
    uin_saved s p n -∗ uin_slot p d -∗ P -∗
    (uin_slot p d -∗ P -∗ if decide (n > uin_limit width) then uin_failure e Φ
      else uin_measured s p n d width shared -∗
        WPs Goto "#1" {{ uin_blocks e s, uin_post s Φ }}) -∗
    WPs Goto "#0" {{ uin_blocks e s, uin_post s Φ }}.
  Proof.
    iIntros "#Hkind #Hshare ([Ha Hn] & (Hx & Hw) & Hh & Hd) Hslot HP Hnext".
    iPoseProof (read_uin_slot (uin_p s) p d) as "#Hslot_read".
    indexed_jump. wps_bind. iApply ("Hslot_read" with "[$Ha $Hslot]"). iIntros "[Ha Hslot]".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind. iApply wp_operand.
    iPoseProof (ua_local _ (uin_p s) with "Hkind") as "#Hlocal".
    iApply ("Hlocal" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
    have Hwidth : unit_kind width ∈ i64 by destruct width.
    iApply (wp_integer_cast _ _ _ _ _ Hv Hwidth). iIntros (k Hk).
    iApply (wps_set_integer _ _ _ _ _ _ _ Hk with "Hw"). iIntros "Hw".
    iPoseProof (ua_local _ (uin_p s) p (uin_slot p d ∗ P)%I i32 (bool_to_Z shared) with "Hshare") as "#Htest".
    wps_bind. iApply ("Htest" with "[$Ha $Hslot $HP]"). iIntros (h Hh) "[Ha [Hslot HP]]".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hh with "Hh"). iIntros "Hh".
    iSpecialize ("Hnext" with "Hslot HP").
    wps_bind. iApply (wp_uin_compare _ width with "[] Hn Hw"); first iApply uin_local_width.
    iIntros "Hn Hw". case_bool_decide as Hover.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iEval (rewrite decide_True; last done) in "Hnext".
      iDestruct (forget_integer with "Hw") as "Hw".
      iDestruct (forget_integer with "Hh") as "Hh".
      iDestruct (forget_pointer _ _ Hd with "Hd") as "Hd".
      indexed_jump. by iApply (wps_uin_failure _ _ p n with "[$Ha $Hn $Hx $Hw $Hh $Hd] Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iEval (rewrite decide_False; last done) in "Hnext".
      indexed_jump. by iApply ("Hnext" with "[$Ha $Hn $Hx $Hw $Hh $Hd]").
  Qed.
End Start.
