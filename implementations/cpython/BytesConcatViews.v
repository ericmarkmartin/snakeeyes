From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import ASCIIMask Increment UTF8FillCode MemCopyModel
  BytesNewFrame BytesNewRow BytesNewMemory BytesNewAllocate BytesGrowth
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatViews
  BytesConcatFrame BytesConcatOutput BytesConcatAllocate BytesConcatNew.

Local Open Scope Z_scope.

Section Results.
  Context `{!refinedcG Σ}.
  Implicit Types (C Q Err R : iProp Σ) (xs ys : list byte).

  Lemma bc_fill_views e s p xs ys C Q :
    fntbl_entry (bc_start e) impl_PyBytes_AS_STRING -∗
    fntbl_entry (ac_copy (bc_buffers e)) memcpy_body -∗
    ac_views (bc_buffers e) s xs ys C -∗
    (C -∗ (p +ₗ 32) ↦ scan_bytes (xs ++ ys) -∗ Q) -∗
    bc_fill e s p (length xs) (length ys) Q.
  Proof.
    iIntros "Hstart Hcopy (%first & %second & Ha & Hb & Hclose) Hpost".
    iExists first, second, xs, ys. iFrame "Hstart Hcopy Ha Hb". iSplit; first done.
    iIntros "Hrow Ha Hb". iApply ("Hclose" with "Ha Hb").
    iIntros "HC". by iApply ("Hpost" with "HC Hrow").
  Qed.

  Lemma bytes_paths_bind d n Err R Err' R' :
    bytes_paths d n Err R -∗ ((Err -∗ Err') ∧ (R -∗ R')) -∗ bytes_paths d n Err' R'.
  Proof.
    iIntros "Hpaths Hnext". rewrite /bytes_paths. case_bool_decide.
    - iDestruct "Hnext" as "[Hnext _]".
      iApply (wp_wand with "Hpaths"). iIntros (v) "Herr". by iApply "Hnext".
    - iSplit.
      + iDestruct "Hpaths" as "[Hoom _]". iDestruct "Hnext" as "[Hnext _]".
        iApply (wp_wand with "Hoom"). iIntros (v) "[$ Herr]". by iApply "Hnext".
      + iDestruct "Hpaths" as "[_ [$ Hclose]]". iDestruct "Hnext" as "[_ Hnext]".
        iIntros "Htracer". by iApply ("Hnext" with "(Hclose Htracer)").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition bc_result d p xs :=
    (bytes_record token d p (length xs) ∗ (p +ₗ 32) ↦ scan_bytes xs)%I.

  Definition bc_copy_entries e d n :=
    (bytes_constructor token d (ac_from (bc_buffers e)) ∗ bytes_bounds token n ∗
     fntbl_entry (bc_start e) impl_PyBytes_AS_STRING ∗
     fntbl_entry (ac_copy (bc_buffers e)) memcpy_body)%I.

  Definition bc_publish d refs xs C Err R (Φ : val -> iProp Σ) :=
    ((C -∗ Err -∗ low_count (bn_type d) refs -∗ Φ (val_of_loc NULL_loc)) ∧
     (∀ p, C -∗ R -∗ low_count (bn_type d) (incremented refs) -∗
       bc_result d p xs -∗ Φ (val_of_loc p)))%I.

  (* The returned descriptor resources are available on both paths.
     In particular the old bytes reference is still live when cleanup
     starts, even if the destination allocation failed. *)
  Lemma bc_views_request e d s xs ys refs C Err R Φ :
    (0 < length xs + length ys)%nat ->
    bc_copy_entries e d (length xs + length ys) -∗ low_count (bn_type d) refs -∗
    bytes_paths d (length xs + length ys) Err R -∗
    bc_lengths s (length xs) (length ys) (ac_views (bc_buffers e) s xs ys C) -∗
    bc_publish d refs (xs ++ ys) C Err R Φ -∗
    bc_request e s (length xs) (length ys) Φ.
  Proof.
    iIntros (Hn) "(Hctor & Hbound & Hstart & Hcopy) Htype Hpaths Hviews Hpost".
    iApply (bc_request_new _ _ _ _ _ _ _ _ Hn with "Hctor Hbound Htype").
    iApply (bytes_paths_bind with "Hpaths"). iSplit.
    - iDestruct "Hpost" as "[Hpost _]". iIntros "Herr Htype Hleft Hright".
      iApply (ac_finish_views with "(Hviews Hleft Hright)").
      iIntros "HC". by iApply ("Hpost" with "HC Herr Htype").
    - iDestruct "Hpost" as "[_ Hpost]". iIntros "HR". iIntros (p) "Hrow Htype Hleft Hright".
      iApply (bc_fill_views with "Hstart Hcopy (Hviews Hleft Hright)").
      iIntros "HC Hbytes". iApply ("Hpost" with "HC HR Htype").
      rewrite /bc_result length_app. by iFrame.
  Qed.
End Results.
