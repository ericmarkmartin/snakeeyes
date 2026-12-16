From caesium Require Import proofmode.
From iris.bi.lib Require Import fractional.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import UTF8ViewCode UTF8ViewRead UTF8ViewEnsure UTF8ViewFrame.

Local Open Scope Z_scope.

Section Warm.
  Context `{!refinedcG Σ}.

  (* Physical cache ownership includes one extra zero byte, even when
     there is also a zero within the payload. The continuation closes
     the runtime row once the borrow ends. *)
  Definition view_kept p (k : loc) data (R : iProp Σ) :=
    (∃ bytes frac, ⌜k.2 ≠ 0 ∧ byte_val <$> bytes = data ∧ (frac ≤ 1)%Qp⌝ ∗
      view_meta p k (character_count data) ∗ k ↦{frac} terminated bytes ∗
      (view_meta p k (character_count data) -∗ k ↦{frac} terminated bytes -∗ R))%I.

  Lemma view_kept_test p k data R :
    view_kept p k data R -∗ ⌜k ≠ NULL_loc⌝ ∗ loc_in_bounds k 0 ∗ view_kept p k data R.
  Proof.
    iIntros "(%bytes & %frac & %Hbytes & Hmeta & Hdata & Hclose)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hdata") as "#Hbounds".
    iSplit; first by iPureIntro; destruct Hbytes as [Hk _]; intros ->. iFrame "Hbounds".
    iExists bytes, frac. by iFrame.
  Qed.

  Lemma view_kept_borrow p k data R :
    view_kept p k data R -∗ view_meta p k (character_count data) ∗
    (view_meta p k (character_count data) -∗ read_loan k data (val_of_loc k) R).
  Proof.
    iDestruct 1 as (bytes frac (Hk & Hdata & Hfrac)) "[$ [[Hdata Hrest] Hclose]]". iIntros "Hmeta".
    iSplit; first by iPureIntro; apply val_to_of_loc.
    iExists k, bytes, (frac / 2)%Qp. iSplit.
    { iPureIntro. split; first apply val_to_of_loc. split; first done.
      split; last done. eapply Qp.lt_le_trans; last exact Hfrac.
      apply Qp.lt_sum. exists (frac / 2)%Qp. by rewrite Qp.div_2. }
    iFrame "Hdata". iIntros "Hdata". iApply ("Hclose" with "Hmeta"). iSplitL "Hdata"; done.
  Qed.

  Lemma view_kept_ready p k data R (K : loc -> Z -> iProp Σ) :
    view_kept p k data R -∗
    (read_loan k data (val_of_loc k) R -∗ K k (character_count data)) -∗
    view_ready p K 0.
  Proof.
    iIntros "Hkept Hnext". iDestruct (view_kept_borrow with "Hkept") as "[Hmeta Hloan]".
    iExists k, (character_count data). iFrame. iIntros "Hmeta".
    by iApply ("Hnext" with "(Hloan Hmeta)").
  Qed.

  Definition view_router e :=
    (view_entries (ve_links e) ∗ fntbl_entry (ve_ensure e)
      (impl_unicode_ensure_utf8 (view_pointer (ve_links e)) (ve_fill e)))%I.

  (* Cached and inline payloads do not need a linked writer. *)
  Theorem wp_view_hot e p k data R (K : loc -> Z -> iProp Σ) :
    view_router e -∗ view_kept p k data R -∗
    (read_loan k data (val_of_loc k) R -∗ K k (character_count data)) -∗
    WP call_ptr (ve_ensure e) p {{ view_status (view_ready p K) }}.
  Proof.
    iIntros "[#Hentries Hensure] Hkept Hnext".
    iDestruct (view_kept_test with "Hkept") as "(%Hk & #Hbound & Hkept)".
    iDestruct (view_kept_borrow with "Hkept") as "[Hmeta Hloan]".
    iApply (wp_unicode_ensure_utf8 with "Hensure Hentries [] Hmeta").
    { by iApply wp_if_precond_alloc. }
    rewrite bool_decide_false; last done. iIntros "Hmeta".
    iExists k, (character_count data). iFrame. iIntros "Hmeta".
    by iApply ("Hnext" with "(Hloan Hmeta)").
  Qed.
End Warm.
