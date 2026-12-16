From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceWrappers Increment ReferenceCounts
  CountWord ReleaseCode Release SharedCount AppendDelBody.

Local Open Scope Z_scope.

Lemma shared_after_retain n :
  shared_step (incremented n) =
    if decide (n + 1 < immortal_threshold) then n else incremented n.
Proof.
  rewrite /shared_step /Immortal.immortal /incremented /immortal_threshold.
  change (max_int u32) with 4294967295. case_bool_decide; case_decide; lia.
Qed.

Lemma increased_shared n : 0 < n -> 1 < incremented n.
Proof. rewrite /incremented. change (max_int u32) with 4294967295. lia. Qed.

Section Consume.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  Definition ua_consume_code wrapper api dealloc :=
    (∃ xdec dec, fntbl_entry wrapper (append_del_body Unicode api xdec) ∗
      fntbl_entry xdec (impl_Py_XDECREF dec) ∗ decrement_code dec dealloc)%I.

  Definition ua_new_code retain :=
    (∃ helper inc, fntbl_entry retain (impl_Py_NewRef helper) ∗
      fntbl_entry helper (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  Lemma wp_ua_newref retain q m :
    ua_new_code retain -∗ count_words q m -∗
    WP call_ptr retain q {{ v, ⌜v = val_of_loc q⌝ ∗ count_words q (incremented m) }}.
  Proof.
    iIntros "(%helper & %inc & Hretain & Hnew & Hinc) [Hlo Hhi]".
    iApply (wp_reference_export _ _ _ _ _ (val_to_of_loc q) with "Hretain").
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc q) with "Hnew").
    iPoseProof (wp_Py_INCREF _ _ _ with "Hinc Hlo") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hlo". by iFrame.
  Qed.

  (* The release can need the state produced by the append, including
     its pending exception and its final slot. *)
  Lemma wp_ua_consume wrapper api dealloc pv q Q :
    ua_consume_code wrapper api dealloc -∗
    WP call_pair api pv q {{ _, can_release dealloc q Q }} -∗
    WP call_pair wrapper pv q {{ _, Q }}.
  Proof.
    iIntros "(%xdec & %dec & Hfn & Hxdec & %check & Hdec & Hbit) Happend".
    iApply (wp_append_del_body with "Hfn"). iApply (wp_wand with "Happend").
    iIntros (v) "Hdrop".
    iAssert (loc_in_bounds q 0) as "#Hq".
    { iDestruct "Hdrop" as (n k _) "[[#Hb _] _]".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hq") as %[z Hz].
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc q) with "Hxdec []").
    { by iApply wp_if_precond_alloc. }
    rewrite decide_False; last by intros ->. by iApply (release_nonnull with "Hdec Hbit Hdrop").
  Qed.

  Lemma wp_ua_consume_shared wrapper api dealloc pv q m Q :
    1 < m -> ua_consume_code wrapper api dealloc -∗ count_words q m -∗
    WP call_pair api pv q {{ _, Q }} -∗
    WP call_pair wrapper pv q {{ _, Q ∗ count_words q (shared_step m) }}.
  Proof.
    iIntros (Hm) "Hcode Hwords Happend".
    iApply (wp_ua_consume with "Hcode"). iApply (wp_wand with "Happend"). iIntros (v) "HQ".
    iPoseProof (can_release_shared dealloc _ _ Hm with "Hwords") as "Hdrop".
    iApply (can_release_mono with "Hdrop"). iIntros "Hwords". by iFrame.
  Qed.
End Consume.
