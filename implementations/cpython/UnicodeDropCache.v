From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen Probe UnicodeRecord UnicodeClass
  UnicodePayload UnicodeAppendWidths UnicodeMoveFrame UnicodeCacheEmpty UnicodeDropFrame
  UnicodeDropData.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Cache.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ) (Ψ : val -> iProp Σ).

  Definition ud_release_cache e p R :=
    (WP call_ptr (um_cache e) p {{ v,
       WP Call (Val (um_free e)) [Val v] {{ _, R }} }})%I.

  (* Destruction releases a separate cache without clearing its
     metadata. No code below this test rereads the freed cache. *)
  Lemma wps_ud_cache_from e r u f p separate P R Ψ :
    reads_flag P (call_ptr (um_has e) p) separate -∗ pointer_word (ud_arg f) p -∗ P -∗
    (P -∗ if separate then ud_release_cache e p R else R) -∗
    (pointer_word (ud_arg f) p -∗ R -∗ WPs Goto "#3" {{ ud_blocks e r u f, Ψ }}) -∗
    WPs Goto "#2" {{ ud_blocks e r u f, Ψ }}.
  Proof.
    iIntros "#Htest Ha HP Hdrop Hnext".
    iPoseProof (ua_local _ (ud_arg f) p _ i32 (bool_to_Z separate) with "Htest") as "#Hlocal".
    ud_jump. wps_bind. iApply ("Hlocal" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
    iSpecialize ("Hdrop" with "HP"). iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct separate; last first.
    - ud_jump. by iApply ("Hnext" with "Ha Hdrop").
    - ud_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (read_cursor with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hdrop"). iIntros (v') "Hfree".
      iApply (wp_wand with "Hfree"). iIntros (z) "HR".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply ("Hnext" with "Ha HR").
  Qed.

  Lemma wps_ud_cache e r u f p c n (Ψ : val -> iProp Σ) :
    um_cache_entries e -∗ pointer_word (ud_arg f) p -∗ initialized_record p c n -∗
    (pointer_word (ud_arg f) p -∗ initialized_record p c n -∗
      WPs Goto "#4" {{ ud_blocks e r u f, Ψ }}) -∗
    WPs Goto "#2" {{ ud_blocks e r u f, Ψ }}.
  Proof.
    iIntros "#Hcache Ha Hrecord Hnext".
    iPoseProof "Hcache" as "[(_ & _ & #Hcompact) _]".
    iPoseProof (read_um_empty e p c n with "Hcache") as "#Htest".
    iApply (wps_ud_cache_from _ _ _ _ _ _ _ (initialized_record p c n) _ with
      "Htest Ha Hrecord []"); first by iIntros "$".
    iIntros "Ha Hrecord".
    iApply (wps_ud_layout _ _ _ _ _ (class_state c) true _ _ _ with
      "Hcompact [] Ha Hrecord [] Hnext").
    - by destruct c.
    - iApply state_access_initialized.
    - by iIntros "$".
  Qed.
End Cache.
