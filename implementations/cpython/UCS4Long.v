From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import UCS4Frame UCS4Entry UCS4Header UCS4Room UCS4Input
  UCS4Arithmetic UnicodeUnit MemCopyModel ReserveCells IntegerCell.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Long.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ucs_done e f p d width s flag Φ :=
    (ucs_data f p d width (character_count s) flag -∗ worker_space f -∗
      ucs_input d width s -∗ p ↦ units UCS4 s -∗
      WPs Goto "#3" {{ ucs_blocks e f, ucs_post f Φ }})%I.

  (* For 4-byte sources the representation already matches the requested
     output. The separate terminator, if any, is written by the caller. *)
  Lemma wps_ucs_long e f p d s flag Φ :
    fntbl_entry (uc_memcpy e) memcpy_body -∗
    ucs_data f p d LongWidth (character_count s) flag -∗ worker_space f -∗
    ucs_input d LongWidth s -∗ ucs_room p (length s) -∗
    ucs_done e f p d LongWidth s flag Φ -∗
    WPs Goto "#29" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "Hcopy ((%Hp & Hp) & (%Hd & Hd) & Hk & Hn & Hf) Hworker Hsrc Hdst Hnext".
    iDestruct (ucs_room_range with "Hdst") as %Hrange.
    iDestruct "Hdst" as "(_ & %old & %Hlen & Hdst)".
    iDestruct "Hsrc" as "(%Hvalid & %q & %zero & %Hzero & Hsrc & Htail)".
    ucs_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_ucs_bytes _ (character_count s) _ Hrange with "Hn"). iIntros (v Hv) "Hn".
    have Hsize : length old = length (units UCS4 s) by rewrite units_length.
    rewrite -ucs_byte_count in Hv.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hsize Hv with "Hcopy Hdst Hsrc") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "(_ & Hdst & Hsrc)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply ("Hnext" with "[$Hp $Hd $Hk $Hn $Hf] Hworker [Hsrc Htail] Hdst"); first done.
    iSplit; first done. iExists q, zero. by iFrame.
  Qed.
End Long.
