From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import GCTrackFrame GCControlCode GCControlState
  GCLinkControls GCDeleteCount ReservePool ReserveHeap ReserveLink.

Local Open Scope Z_scope.

(* Freeing an untracked temporary object can restore the count without
   undoing a collection request raised at allocation time. *)
Definition after_transient z :=
  CollectorState (allocations_count z) (collection_threshold z) (collection_enabled z)
    (collection_busy z) (breaker_bits (after_link z)).

Section Accounting.
  Context `{!refinedcG Σ}.
  Variable collecting word : Z -> iProp Σ.

  Lemma transient_context e a c pool t interp cls mt w z :
    gc_tls e = thread_tls c -> 0 ≤ allocations_count z ->
    reserve_heap a c pool t interp cls mt w None -∗
    allocation_controls interp collecting word (after_link z) -∗
    gc_context e t interp ∗ allocation_count interp (allocations_count z + 1) ∗
      (gc_context e t interp -∗
       allocation_count interp (after_delete (allocations_count z + 1)) -∗
       reserve_heap a c pool t interp cls mt w None ∗
       allocation_controls interp collecting word (after_transient z)).
  Proof.
    iIntros (Htls Hn) "(Hclass & Hpending & (#Hb & Htls & Hfield) & Hrest)
      ((#Hgc & Hcount & Hthreshold & Hcell) & Hbusy & Hbits)".
    iSplitL "Htls Hfield".
    { rewrite /gc_context Htls. iFrame. by rewrite -reserve_interpreter_size. }
    iFrame "Hcount". rewrite (link_delete_count _ Hn).
    iIntros "(_ & Htls & Hfield) Hcount". iEval (rewrite Htls) in "Htls".
    iSplitL "Hclass Hpending Htls Hfield Hrest".
    - iFrame "Hclass Hpending". rewrite /reserve_store. iFrame "Hrest". by iFrame "Hb ∗".
    - rewrite /allocation_controls /gc_controls /after_transient /after_link /=. by iFrame "Hgc ∗".
  Qed.
End Accounting.
