From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment ReferenceCounts Immortal Decrement
  ReleaseCode CountWord ListResizeFrame.

Local Open Scope Z_scope.

(* A temporary retain can cross the immortal threshold. Rolling it back
   undoes the logical reference, but the physical high bit stays set. *)
Definition rollback_count k :=
  if immortal (incremented k) then incremented k else k.

Lemma rollback_matches refs k :
  count_matches refs k -> count_matches refs (rollback_count k).
Proof.
  intros Hmatch. rewrite /rollback_count /immortal. case_bool_decide; last done.
  by apply immortal_sticky; first apply count_increment.
Qed.

Lemma rollback_mortal k :
  0 < k <= max_int u32 -> immortal (incremented k) = false ->
  incremented k = k + 1 ∧ incremented k ≠ max_int u32.
Proof.
  rewrite /immortal bool_decide_eq_false /incremented /immortal_threshold.
  change (max_int u32) with 4294967295. lia.
Qed.

Section Rollback.
  Context `{!refinedcG Σ}.

  (* The original narrowing cast suffices through the largest mortal
     value. The checked sign-bit variant handles the full unsigned range. *)
  Definition rollback_entries e k : iProp Σ :=
    (fntbl_entry (resize_dec e) (impl_Py_DECREF (resize_dealloc e) (resize_immortal e)) ∗
      ((⌜incremented k < immortal_threshold⌝ ∗
        fntbl_entry (resize_immortal e) impl__Py_IsImmortal) ∨
        fntbl_entry (resize_immortal e) impl_snakeeyes_immortal_bit))%I.

  Lemma wp_append_rollback e q k :
    0 < k ≤ max_int u32 ->
    rollback_entries e k -∗ low_count q (incremented k) -∗ upper_half q -∗
    WP call_ptr (resize_dec e) q {{ _, low_count q (rollback_count k) ∗ upper_half q }}.
  Proof.
    iIntros (Hk) "[#Hfn Hcheck] Hlo Hhi".
    iDestruct (join_count with "Hlo Hhi") as (frac Hfrac) "[Hfull Hclose]".
    have Hinc : 1 < incremented k ≤ max_int u32.
    { rewrite /incremented. change (max_int u32) with 4294967295 in *. lia. }
    have Hrange : incremented k ∈ u32 by change (0 ≤ incremented k ≤ max_int u32); lia.
    iApply (wp_Py_DECREF with "Hfn [Hcheck] Hfull").
    - lia.
    - intros Hm. destruct (rollback_mortal _ Hk Hm). naive_solver.
    - iDestruct "Hcheck" as "[[%Hsmall Hcheck]|Hcheck]".
      + by iApply (wp_immortal_signed with "Hcheck").
      + by iApply (wp_immortal_bit with "Hcheck").
    - rewrite /release_next /rollback_count.
      destruct (immortal (incremented k)) eqn:Hi.
      + iIntros "Hword !>". by iApply ("Hclose" with "[] [] Hword").
      + rewrite decide_False; last lia.
        destruct (rollback_mortal _ Hk Hi) as [Hsmall Hne].
        replace (incremented k - 1) with k by lia. iIntros "Hword !>".
        destruct Hfrac as [Hbot| ->]; first contradiction.
        iApply ("Hclose" with "[] [] Hword"); iPureIntro; [change (0 ≤ k ≤ max_int u32)|]; lia.
  Qed.
End Rollback.
