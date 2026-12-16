From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import CharKind MemoryGC UnicodeUnit UnicodeMoveFrame
  UnicodeInplaceMath UnicodeInplaceStart UnicodeInplaceFinish UnicodeInplace
  UnicodeInplaceFields UnicodeInplaceImage UnicodeInplacePublish.

Local Open Scope Z_scope.

Section Reallocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uin_reply e p bits width old n d before cache Φ :=
    ((uin_header token p bits old d before (uin_clean cache) -∗ uin_failure e Φ) ∧
     (∀ r out, ⌜r ≠ NULL_loc ∧ uin_image width n before out⌝ -∗
       uin_header token p bits n r out (uin_clean cache) -∗ uin_final e n Φ))%I.

  Lemma uin_request_memory e p bits width old n d before cache Φ :
    0 < n -> kind_bits bits = unit_kind width ->
    realloc_api (aligned_ticket token) ObjectDomain (um_realloc e) -∗
    uin_writes e cache -∗ uin_header token p bits old d before (uin_clean cache) -∗
    uin_reply e p bits width old n d before cache Φ -∗
    uin_allocate e p n d width (uin_shared cache) Φ.
  Proof.
    iIntros (Hn Hkind) "#Hapi Hwrites (Hlen & Hslot & Hstate & Hview & Hdata & Hside) Hnext".
    iIntros (v Hv).
    iPoseProof ("Hapi" $! d v (Some before) (uin_sizeof width n) with "[] Hdata")
      as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (z) "(%r & %Hr & Hreply)".
    iDestruct "Hreply" as "[[-> Hbuf]|(%raw & [%Hnz %Hresize] & Hbuf)]".
    - iLeft. iSplit; first done. iDestruct "Hnext" as "[Hfail _]".
      iApply "Hfail". rewrite /uin_header /uin_row /uin_fields. by iFrame.
    - destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
      iRight. iExists r. iSplit; first done.
      iAssert (loc_in_bounds r 0) as "#Hb".
      { iDestruct "Hbuf" as "[_ Hraw]". by iApply heap_mapsto_loc_in_bounds_0. }
      iSplitR; first by iApply wp_if_precond_alloc.
      iDestruct "Hnext" as "[_ Hnext]".
      iApply (uin_publish _ _ _ _ _ _ _ _ _ _ _ _ _ Hn Hkind Hresize with
        "Hwrites Hlen Hslot Hstate Hview Hbuf").
      iIntros (out Hout) "Hheader". by iApply ("Hnext" with "[] Hheader").
  Qed.
End Reallocate.
