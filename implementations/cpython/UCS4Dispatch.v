From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UnicodeFetch MemCopyModel
  UCS4Entry UCS4Frame UCS4Header UCS4Room UCS4Tail UCS4Input UCS4Long UCS4Branch UCS4Start UCS4Loops.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ucs_arm width :=
  match width with ByteWidth => "#7" | ShortWidth => "#18" | LongWidth => "#29" end.

Section Convert.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ucs_library e width :=
    match width with LongWidth => fntbl_entry (uc_memcpy e) memcpy_body | _ => emp end%I.

  Lemma select_worker f byte :
    worker_space f ⊣⊢
    convert_space (narrow_slots f byte) ∗ convert_space (narrow_slots f (negb byte)).
  Proof. destruct byte; first done. apply bi.sep_comm. Qed.

  Lemma wps_ucs_narrow e f byte p d s flag Φ :
    let width := narrow_width byte in
    ucs_data f p d width (character_count s) flag -∗ worker_space f -∗
    ucs_input d width s -∗ ucs_room p (length s) -∗
    ucs_done e f p d width s flag Φ -∗
    WPs Goto (narrow_begin byte) {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    intros width. iIntros "(Hp & Hd & Hkind & Hn & Hflag) Hworker Hsrc Hdst Hnext".
    iEval (rewrite (select_worker f byte)) in "Hworker". iDestruct "Hworker" as "[Ha Hb]".
    iApply (wps_ucs_start _ _ byte with "Hd Hp Hn Ha Hsrc").
    iIntros "Hd Hp Hn Hcursors Hsrc".
    iApply (wps_ucs_loops _ _ byte with "Hcursors Hsrc Hdst"). iIntros "Ha Hsrc Hdst".
    iApply ("Hnext" with "[$Hp $Hd $Hkind $Hn $Hflag] [Ha Hb] Hsrc Hdst").
    rewrite (select_worker f byte). by iFrame.
  Qed.

  (* The three representation tags exhaust the physical invariant.
     The generated __builtin_unreachable path needs no entry. *)
  Lemma wps_ucs_select e f width Φ :
    integer_field (uf_kind f) i32 (unit_kind width) -∗
    (integer_field (uf_kind f) i32 (unit_kind width) -∗
      WPs Goto (ucs_arm width) {{ ucs_blocks e f, ucs_post f Φ }}) -∗
    WPs Goto "#2" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "(%Hk & %v & %Hv & Hk) Hnext". ucs_jump.
    iApply (wps_kind_eq _ _ _ 1 _ _ _ _ _ Hk Hv with "Hk"); first done. iIntros "Hk".
    destruct width.
    - iApply "Hnext". iSplit; first done. iExists v. by iFrame.
    - ucs_jump. iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Hk Hv with "Hk"); first done. iIntros "Hk".
      iApply "Hnext". iSplit; first done. iExists v. by iFrame.
    - ucs_jump. iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Hk Hv with "Hk"); first done. iIntros "Hk".
      ucs_jump. iApply (wps_kind_eq _ _ _ 4 _ _ _ _ _ Hk Hv with "Hk"); first done. iIntros "Hk".
      iApply "Hnext". iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma wps_ucs_convert e f p d width s flag Φ :
    ucs_library e width -∗ ucs_data f p d width (character_count s) flag -∗ worker_space f -∗
    ucs_input d width s -∗ ucs_room p (length s) -∗
    ucs_done e f p d width s flag Φ -∗
    WPs Goto "#2" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "Hlib (Hp & Hd & Hk & Hn & Hflag) Hworker Hsrc Hdst Hnext".
    iApply (wps_ucs_select with "Hk"). iIntros "Hk".
    iAssert (ucs_data f p d width (character_count s) flag) with "[Hp Hd Hk Hn Hflag]" as "Hdata"; first by iFrame.
    destruct width.
    - by iApply (wps_ucs_narrow _ _ true with "Hdata Hworker Hsrc Hdst Hnext").
    - by iApply (wps_ucs_narrow _ _ false with "Hdata Hworker Hsrc Hdst Hnext").
    - by iApply (wps_ucs_long with "Hlib Hdata Hworker Hsrc Hdst Hnext").
  Qed.

  Theorem wps_ucs_transfer e f p d width s flag Φ :
    ucs_library e width -∗ ucs_idle f -∗ ucs_data f p d width (character_count s) flag -∗
    worker_space f -∗ ucs_input d width s -∗
    ucs_room p (length (required (bool_decide (flag ≠ 0)) s)) -∗
    (ucs_input d width s -∗ p ↦ units UCS4 (required (bool_decide (flag ≠ 0)) s) -∗
      Φ (val_of_loc p)) -∗
    WPs Goto "#2" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "Hlib Hidle Hdata Hworker Hinput Hroom Hnext".
    iDestruct (split_ucs_tail with "Hroom") as "[Hdst Htail]".
    iApply (wps_ucs_convert with "Hlib Hdata Hworker Hinput Hdst").
    iIntros "Hdata Hworker Hinput Hdst".
    iApply (wps_ucs_finish with "Hidle Hdata Hworker Hdst Htail"). by iApply "Hnext".
  Qed.
End Convert.
