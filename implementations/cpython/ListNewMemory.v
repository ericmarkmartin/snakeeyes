From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Construction Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC ListVacant ListNewFrame
  ListNewFinish ListNewCalloc.

Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Context {O : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ptr : O -> loc.

  (* The object has already been reserved. Zeroed storage supplies all
     its holes at once. An allocation failure returns the reservation
     to the runtime before reporting the error. *)
  Lemma list_calloc_from_memory e p n Φ :
    0 < n -> calloc_api (aligned_ticket token) MemDomain (ln_calloc e) -∗
    (list_rollback e p Φ ∧
      (∀ base, builder_slots token ptr base (vacant n) -∗ list_commit e p base n Φ)) -∗
    list_calloc e p n Φ.
  Proof.
    iIntros (Hn) "#Hapi Hcase". iIntros (u v Hu Hv).
    iPoseProof ("Hapi" $! u v n 8 with "[] []") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
    iDestruct "Hresult" as (base Hr) "[%Hnull|Hdata]".
    - subst base. iExists NULL_loc. rewrite decide_True; last done.
      iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      by iDestruct "Hcase" as "[$ _]".
    - iDestruct "Hdata" as (data [Hnz Halloc]) "[Hticket Hdata]".
      iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hdata") as "#Hb".
      iExists base. iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      rewrite decide_False; last done. iDestruct "Hcase" as "[_ Hsuccess]".
      iApply "Hsuccess". rewrite /builder_slots decide_False;
        last by rewrite /vacant repeat_length; lia.
      rewrite builder_bytes_vacant; last lia.
      rewrite -(calloc_bytes _ _ _ _ _ Halloc). by iFrame.
  Qed.
End Allocate.
