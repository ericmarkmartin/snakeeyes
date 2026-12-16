From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binding SavedRetry.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool
  ReserveHeap ReserveTake.

Section Retry.
  Context `{!refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable r : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c r t interp cls mt).
  Local Notation reply := (after_retry r interp cls).
  Implicit Types (P Q : reserve_world -> val -> iProp Σ).

  (* The first error becomes the caller's property. The retry receives
     the same heap with a cleared indicator and one fewer error if a
     reserve node was available. *)
  Lemma retry_recovered call get pool P :
    take_entries c get -∗ recovered env c r t interp cls mt pool -∗
    (heap (consume_reserve pool) None -∗ WP call {{ P (consume_reserve pool) }}) -∗
    retry_calls call get (reply P pool) (val_of_loc NULL_loc).
  Proof.
    iIntros "Hget Hpending Hnext".
    iLeft. iSplit; first by rewrite /pointer_value val_to_of_loc.
    iPoseProof (wp_take_recovered with "Hget Hpending") as "Htake".
    iApply (wp_wand with "Htake"). iIntros (u) "[Hsaved Hheap]".
    iSplit.
    { iDestruct "Hsaved" as "[%Hu _]". destruct Hu as [-> Hnz].
      iPureIntro. exists (selected_error interp pool). by rewrite /pointer_value val_to_of_loc. }
    iApply (wp_wand with "(Hnext Hheap)"). iIntros (v) "H". iFrame.
  Qed.

  Lemma retry_completed call get pool P (p : loc) :
    p.2 ≠ 0 -> loc_in_bounds p 0 -∗ P pool (val_of_loc p) -∗
    retry_calls call get (reply P pool) (val_of_loc p).
  Proof.
    iIntros (Hp) "#Hb H". iRight. iExists p.
    iSplit; first by rewrite /pointer_value val_to_of_loc.
    iSplitR; first by iApply wp_if_precond_alloc.
    iFrame "H". iPureIntro. exists p. by rewrite /pointer_value val_to_of_loc.
  Qed.

  Lemma retry_frame call get pool P Q v :
    retry_calls call get (reply P pool) v -∗
    (∀ state result, P state result -∗ Q state result) -∗
    retry_calls call get (reply Q pool) v.
  Proof.
    iIntros "H Hk". iApply (retry_calls_wand with "H").
    iIntros ([u|] z) "[$ H]"; by iApply "Hk".
  Qed.
End Retry.
