From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import GCTrackFrame GCTrack GCLinkFields
  NoMemoryGuard ReserveState ReservePool ReserveHeap.

Section Remainder.
  Context `{!refinedcG Σ}.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap e c d t interp cls mt).
  Local Notation head := (young_head interp).

  (* A constructor can append its new object before returning the
     remaining resources to the reserve interpretation. *)
  Definition reserve_remainder items err : iProp Σ :=
    (∀ objects, track_context c t interp head -∗ gc_generation head objects -∗
       heap (ReserveWorld items objects) err)%I.

  Lemma open_generation w err :
    heap w err -∗ track_context c t interp head ∗ gc_generation head (tracked_objects w) ∗
      reserve_remainder (free_errors w) err.
  Proof.
    iIntros "(Hclass & Hpending & (#Hb & Htls & Hfield) & Hhead & Hnum & Hfree &
      Htype & Hcount & Htrace & Hgen & Hlist)".
    iFrame "Hlist". iSplitL "Htls Hfield Hgen"; first by iFrame.
    iIntros (objects) "(Htls & Hfield & Hgen) Hlist".
    iFrame "Hclass Hpending". rewrite /reserve_store.
    iFrame "Hhead Hnum Hfree Htype Hcount Htrace Hgen Hlist". by iFrame "Hb ∗".
  Qed.
End Remainder.
