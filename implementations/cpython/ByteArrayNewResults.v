From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary BufferLayout.
From SnakeEyes.CPython Require Import GCType GCReference Increment UnicodeAllocation
  ByteArrayNewStorage ByteArrayNewRow ByteArrayNewFrame ByteArrayNewHeader.

Local Open Scope Z_scope.

Section Results.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Err : iProp Σ) (K : loc -> iProp Σ) (data : option (list byte)).

  Definition array_report e Err :=
    (WP Call (Val (an_oom e)) [] {{ r, ⌜val_to_loc r = Some NULL_loc⌝ ∗ Err }})%I.

  Definition array_unwind e p Err :=
    (array_owned token e p -∗ array_remaining p -∗ pointer_cell (p +ₗ 32) NULL_loc -∗
      WP call_ptr (an_dec e) p {{ _, array_report e Err }})%I.

  Definition array_deliver e p n data Err K :=
    ((if decide (n = 0%nat) then emp else array_unwind e p Err) ∧
      (array_owned token e p -∗ array_row token p n data -∗ K p))%I.

  (* A failed allocation can only report an exception and return
     NULL. A non-null result consumes the completed row. *)
  Definition array_services e n data Err K :=
    (if bool_decide (Z.of_nat n = max_int i64) then array_report e Err else
       basic_size (an_type e) 56 ∗
       (basic_size (an_type e) 56 -∗
        (array_report e Err ∧
         (∃ refs, low_count (an_type e) refs ∗ tracer_disabled (array_rt e) ∗
           ∀ p, ⌜p ≠ NULL_loc⌝ -∗ low_count (an_type e) (incremented refs) -∗
             tracer_disabled (array_rt e) -∗ array_deliver e p n data Err K))))%I.

  Lemma array_report_null e Err K :
    array_report e Err -∗ WP Call (Val (an_oom e)) [] {{ unicode_space Err K }}.
  Proof.
    iIntros "H". iApply (wp_wand with "H"). iIntros (r) "H". by iLeft.
  Qed.

  Lemma prepare_array e n data Err K :
    array_services e n data Err K -∗ array_prepare token e n data (unicode_space Err K).
  Proof.
    rewrite /array_prepare /array_services.
    destruct (bool_decide (Z.of_nat n = max_int i64)); first apply array_report_null.
    iIntros "[$ Hnext] Hsize". iSpecialize ("Hnext" with "Hsize"). iSplit.
    - iDestruct "Hnext" as "[Hoom _]". iApply (wp_wand with "Hoom").
      iIntros (r) "[$ Herr]". iLeft. iFrame. by rewrite val_to_of_loc.
    - iDestruct "Hnext" as "[_ (%refs & Htype & Htrace & Hnext)]".
      iExists refs. iFrame "Htype Htrace". iIntros (p Hnz) "Htype Htrace".
      iSpecialize ("Hnext" $! p with "[//] Htype Htrace"). iSplit.
      + iDestruct "Hnext" as "[Hfail _]". destruct (decide (n = 0%nat)); first done.
        iIntros "Howner Hrest Hdata".
        iApply (wp_wand with "(Hfail Howner Hrest Hdata)"). iIntros (u) "Hoom".
        by iApply array_report_null.
      + iDestruct "Hnext" as "[_ Hsuccess]". iIntros "Howner Hrow".
        iRight. iExists p. iSplit; first done.
        iAssert (loc_in_bounds p 0) as "#Hp".
        { iDestruct "Hrow" as (base) "[[[#Hb _] _] _]".
          iApply (loc_in_bounds_shorten with "Hb"). lia. }
        iSplitR; first by iApply wp_if_precond_alloc. by iApply ("Hsuccess" with "Howner Hrow").
  Qed.
End Results.
