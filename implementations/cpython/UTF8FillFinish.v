From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeInline UTF8ViewEnsure
  UTF8ViewFields UTF8FillCode UTF8FillFrame UTF8FillBuffer UTF8FillAllocate
  UTF8FillCopy UTF8FillInstall UTF8FillResult MemCopyModel.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.
  Implicit Types (P : Z -> iProp Σ).

  Lemma wps_encoder_failed e f P :
    ff_string f ↦|void*| -∗ fill_header_space f -∗
    ff_end f ↦|void*| -∗ fill_start_space f -∗
    writer_cleanup e (ff_writer f) (P (-1)) -∗
    WPs Goto "#6" {{ fill_blocks e f, fill_post f (view_status P) }}.
  Proof.
    iIntros "Ha Hheader Hend Hstart Hdrop". data_jump. rewrite /AddrOf.
    wps_bind. iApply (wp_wand with "Hdrop"). iIntros (v) "[Hwriter Hbad]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. rewrite /fill_post /fill_scratch /view_status. by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wps_cache_failed e f h path bytes P :
    ff_string f ↦|void*| -∗ fill_header_space f -∗
    ff_end f ↦|void*| -∗ fill_start_space f -∗
    writer_ready token e h (ff_writer f) path bytes P -∗
    WPs Goto "#4" {{ fill_blocks e f, fill_post f (view_status P) }}.
  Proof.
    iIntros "Ha Hheader Hend Hstart (Hcache & Hdata & Hdrop)".
    data_jump. rewrite /AddrOf. wps_bind.
    iApply (wp_wand with "(Hdrop Hdata)"). iIntros (v) "[Hwriter [Hfail _]]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_wand with "(Hfail Hcache)"). iIntros (u) "Hbad".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. rewrite /fill_post /fill_scratch /view_status. by iFrame.
  Qed.

  Lemma wps_cache_success e f h k path bytes P :
    fntbl_entry (fe_copy e) memcpy_body -∗ cache_setters e -∗
    pointer_word (ff_string f) h -∗ fill_header_space f -∗ ff_end f ↦|void*| -∗
    copy_cells f k (writer_start (ff_writer f) path) (length bytes) -∗
    cache_room token (length bytes) k -∗ writer_ready token e h (ff_writer f) path bytes P -∗
    WPs Goto "#3" {{ fill_blocks e f, fill_post f (view_status P) }}.
  Proof.
    iIntros "Hcopy Hset Ha Hheader Hend Hcells Hroom (Hcache & [Hfields Hdata] & Hdrop)".
    data_jump. rewrite /AddrOf.
    iApply (wps_cache_copy with "Hcopy Hcells Hroom Hdata"). iIntros "Hcells Hblock Hdata".
    iApply (wps_cache_install with "Hset Ha Hcells Hcache"). iIntros "Ha Hstart Hcache".
    wps_bind. iApply (wp_wand with "(Hdrop [$Hfields $Hdata])").
    iIntros (v) "[Hwriter [_ Hcommit]]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. rewrite /fill_post /fill_scratch /view_status.
    iFrame "Ha Hheader Hend Hstart Hwriter". iExists 0. iSplit; first done.
    by iApply ("Hcommit" with "Hcache Hblock").
  Qed.
End Finish.
