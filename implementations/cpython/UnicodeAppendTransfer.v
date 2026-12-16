From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceWrappers Increment Retain
  ReleaseCode SharedCount Release CountWord ReserveCells UnicodeJoinFrame
  UnicodeAppendStore.

Local Open Scope Z_scope.

Section Transfer.
  Context `{!refinedcG Σ}.
  Implicit Types (Q R D : iProp Σ).

  Definition ua_transfer_code e dealloc :=
    (∃ check inc,
      fntbl_entry (ua_dec e) (impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit ∗
      fntbl_entry (ua_inc e) (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  (* D can return the same count that the second call needs. This
     permits the two arguments to be the very same empty singleton. *)
  Definition ua_transfer dealloc p q Q :=
    (∃ D, can_release dealloc p D ∗ (D -∗ can_retain q Q))%I.

  Lemma ua_take_counts e dealloc pv p q Q R :
    ua_transfer_code e dealloc -∗ ua_transfer dealloc p q Q -∗ pointer_word pv p -∗
    (pointer_word pv q -∗ Q -∗ R) -∗ ua_take e pv p q R.
  Proof.
    iIntros "(%check & %inc & Hdec & Htest & Hnew & Hinc) (%D & Hrel & Hnext) Hslot Hk".
    iPoseProof (release_nonnull with "Hdec Htest Hrel") as "Hdrop".
    iApply (wp_wand with "Hdrop"). iIntros (v) "HD".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc q) with "Hnew").
    iPoseProof (wp_retain with "Hinc (Hnext HD)") as "Hretain".
    iApply (wp_wand with "Hretain"). iIntros (r) "HQ". iSplit; first done.
    iApply (ua_place_from with "Hslot"). iIntros "Hslot". by iApply ("Hk" with "Hslot HQ").
  Qed.

  Definition ua_empty_count p := count_words p (max_int u32).

  Lemma ua_release_empty dealloc p :
    ua_empty_count p -∗ can_release dealloc p (ua_empty_count p).
  Proof.
    iIntros "Hwords". by iApply (can_release_shared _ _ (max_int u32) with "Hwords").
  Qed.

  Lemma ua_transfer_empty dealloc p q n :
    0 < n -> ua_empty_count p -∗ low_count q n -∗
    ua_transfer dealloc p q (ua_empty_count p ∗ low_count q (incremented n)).
  Proof.
    iIntros (Hn) "Hp Hq". iExists (ua_empty_count p).
    iSplitL "Hp"; first by iApply ua_release_empty.
    iIntros "Hp". iExists n. iFrame "Hq". iSplit; first done.
    iIntros "Hq". iModIntro. by iFrame.
  Qed.

  Lemma ua_transfer_self dealloc p :
    ua_empty_count p -∗ ua_transfer dealloc p p (ua_empty_count p).
  Proof.
    iIntros "Hp". iExists (ua_empty_count p).
    iSplitL "Hp"; first by iApply ua_release_empty.
    iIntros "[Hlo Hhi]". iExists (max_int u32). iFrame "Hlo". iSplit; first done.
    iIntros "Hlo". iModIntro. by iFrame.
  Qed.
End Transfer.
