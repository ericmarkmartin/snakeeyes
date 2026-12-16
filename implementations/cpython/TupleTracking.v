From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReservePool Increment Payload GCHeader GCTrackFrame GCTrack
  InitVar TupleSlots TupleCollectCode TupleArrayFrame TupleCollectModel TupleSupply.

Local Open Scope Z_scope.

Section Tracking.
  Context `{!refinedcG Σ}.
  Variable reserve : reserve_world -> option loc -> iProp Σ.

  Definition tuple_tracking a p :=
    (∃ c t interp head objects, track_entries c (ta_track a) ∗
      track_context c t interp head ∗ gc_generation head objects ∗ gc_fresh p ∗
      (track_context c t interp head -∗ gc_generation head (objects ++ [p]) -∗
        ∃ pool, reserve pool None))%I.

  (* The close continuation can preserve the updated generation in the
     runtime, independently of the root and array publication update. *)
  Lemma wp_tuple_tracking a p :
    tuple_tracking a p -∗
    WP call_ptr (ta_track a) p {{ _, ∃ pool, reserve pool None }}.
  Proof.
    iDestruct 1 as (c t interp head objects) "(Hentries & Hctx & Hg & Hfresh & Hclose)".
    iPoseProof (wp_track_append with "Hentries Hctx Hg Hfresh") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hctx Hg]".
    by iApply ("Hclose" with "Hctx Hg").
  Qed.

  Lemma tuple_size_word p n :
    size_word p n -∗ var_size p n.
  Proof.
    iIntros "(#Hb & %Ha & Hslot)". iDestruct "Hslot" as (v Hv) "Hslot".
    iSplit; first done. iSplit; first done. iExists 1%Qp, v. by iFrame.
  Qed.

  Context `{Countable Id}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable effects : sequence_effects Id loc.
  Local Notation cls := (family_class effects TuplePayload).

  Definition tuple_shell a w n p :=
    (∃ x, ⌜p = ptr x ∧ new_tuple_at effects w x ∧ outside x = 0%nat⌝ ∗
      loc_in_bounds p (ly_size struct_tupleobject) ∗
      inline_space (tuple_start p) (Z.to_nat n) ∗ tuple_tracking a p)%I.

  Lemma tuple_blank_from_shell a w n p :
    tuple_shell a w n p -∗ low_count (ptr cls) (max_int u32) -∗
    written_header p (ptr cls) (Some n) -∗ tuple_blank ptr outside reserve effects a w n p.
  Proof.
    iIntros "Hshell Hsat (Htype & Hlo & Hhi & Hsize)".
    iDestruct "Hshell" as (x Hx) "(Hb & Hspace & Htrack)".
    iExists x. iFrame. iSplit; first done.
    iSplitL "Htype"; first by iApply type_word_borrow.
    iSplitL "Hsize"; first by iApply tuple_size_word. by iApply wp_tuple_tracking.
  Qed.
End Tracking.
