From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReserveCells Increment ReleaseCode SharedRelease
  BytesNewFrame BytesNewRow BytesReallocFrame BytesReallocUnpack BytesRealloc
  BytesReallocDrop BytesReallocSize BytesReallocFresh BytesReallocShared.

Local Open Scope Z_scope.

Section Stable.
  Context `{!refinedcG Σ}.

  Definition br_release_code e :=
    (∃ dealloc check, fntbl_entry (br_dec e) (impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  Lemma wp_br_release e p t flags old count (Q : iProp Σ) :
    1 < count -> br_release_code e -∗ br_shared_header p t flags old count -∗
    (br_shared_header p t flags old (after_shared_release count) -∗ Q) -∗
    WP call_ptr (br_dec e) p {{ _, Q }}.
  Proof.
    iIntros (Hshared) "(%dealloc & %check & Hdec & Htest) (Htype & Hflags & Hsize & Hlo & Hhi) Hnext".
    iPoseProof (wp_shared_release _ _ _ _ _ Hshared with "Hdec Htest Hlo Hhi") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hlo Hhi]". by iApply ("Hnext" with "[$]").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Err R : iProp Σ).

  Definition br_replaced e pv n xs refs Err R (v : val) :=
    ((⌜v = i2v (-1) i32⌝ ∗ br_null false pv ∗ Err ∗ low_count (bn_type (br_new e)) refs) ∨
      (⌜v = i2v 0 i32⌝ ∗ ∃ q, pointer_word pv q ∗ bytes_record token (br_new e) q n ∗
        br_payload q xs n ∗ low_count (bn_type (br_new e)) (incremented refs) ∗ R))%I.

  (* With a shared old object there is no last-reference callback.
     Its count guard ensures that the final test observes the pointer
     installed by the allocation or copy, even on failure. *)
  Lemma br_release_fresh e pv p t flags old count n xs refs Err R (Φ : val -> iProp Σ) :
    1 < count -> br_release_code e -∗ br_shared_header p t flags old count -∗
    br_fresh token e pv n xs refs Err R -∗
    (∀ v, br_shared_header p t flags old (after_shared_release count) -∗
      br_replaced e pv n xs refs Err R v -∗ Φ v) -∗
    br_decrement e pv p Φ.
  Proof.
    iIntros (Hcount) "Hcode Hhead Hfresh Hnext".
    iApply (wp_br_release _ _ _ _ _ _ _ Hcount with "Hcode Hhead"). iIntros "Hhead".
    iDestruct "Hfresh" as "[[Hp Herr]|(%q & Hp & Hrecord & Htail)]".
    - iLeft. iExists false. iFrame "Hp". iIntros "Hp". iApply ("Hnext" with "Hhead"). iLeft. by iFrame.
    - iAssert (loc_in_bounds q 0) as "#Hb".
      { iDestruct "Hrecord" as "((_ & #Hb & _) & _)".
        iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iRight. iExists q. iFrame "Hp Hb". iIntros "Hp". iApply ("Hnext" with "Hhead").
      iRight. iSplit; first done. iExists q. by iFrame.
  Qed.
End Stable.
