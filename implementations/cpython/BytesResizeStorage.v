From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed.
From SnakeEyes.CPython Require Import IntegerCell BufferStorage UnicodeAllocation
  UTF8FillFrame UTF8FillBuffer UTF8FillResult UTF8FillKnown BytesWriterRow
  BytesWriterFrame BytesWriterArea BytesWriterCleanup BytesWriter BytesResizeFrame
  BytesResizeRow BytesResizeCleanup.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.
  Implicit Types (Err R : iProp Σ).

  Definition writer_services e w n Err R :=
    (if bool_decide (n ≤ 512)%nat then R
     else ∃ g, growth_entries e w g ∗ growth_request g n Err (growth_release w n R))%I.

  (* On success the encoder can fill any prefix of its requested
     capacity. The end pointer passed to the cache writer can be
     one past that prefix. Allocation failure still leaves a valid
     writer for the outer cleanup. *)
  Definition reserved_storage e wr n Err R :=
    unicode_space (writer_cleanup e wr Err)
      (λ p, byte_block p n ∗ ∀ data, writer_filled p n data -∗
        prepared_bytes e data Err R wr (val_of_loc (p +ₗ Z.of_nat (length data))))%I.

  Lemma reserved_storage_ok e wr p n Err R :
    byte_block p n -∗
    (∀ data, writer_filled p n data -∗
      prepared_bytes e data Err R wr (val_of_loc (p +ₗ Z.of_nat (length data)))) -∗
    reserved_storage e wr n Err R (val_of_loc p).
  Proof.
    iIntros "Hroom Hresume".
    iAssert (loc_in_bounds p 0) as "#Hb".
    { iDestruct "Hroom" as (raw Hraw) "Hraw". by iApply heap_mapsto_loc_in_bounds_0. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
    iRight. iExists p. iSplit.
    { iPureIntro. split; first done. intros Heq. by rewrite Heq in Hid. }
    iSplitR; first by iApply wp_if_precond_alloc. by iFrame.
  Qed.

  Lemma grown_storage e w g wr n Err R v :
    growth_entries e w g -∗ integer_field (wr +ₗ 16) i64 0 -∗
    growth_result wr n [] Err (growth_release w n R) v -∗
    prepare_resized wr (Z.of_nat n) (reserved_storage e wr n Err R) v.
  Proof.
    iIntros "(_ & _ & _ & _ & _ & Hdrop) Hmin [[Hsrc Hback] Hresult]".
    iSpecialize ("Hback" with "Hsrc").
    iPoseProof (forget_integer with "Hmin") as "Hmin".
    iDestruct "Hresult" as "[(-> & Hheader & Hnull & Herr)|Hsuccess]".
    - iExists NULL_loc. iSplit; first by rewrite val_to_of_loc. iFrame "Hmin".
      iIntros "Hmin". iLeft. iSplit; first by rewrite val_to_of_loc.
      by iApply (growth_drop_null with "Hdrop Hheader Hmin Hnull Hback Herr").
    - iDestruct "Hsuccess" as (owner t [-> Hnz]) "(Hheader & (_ & _ & Hroom) & Hrelease)".
      rewrite /writer_end length_nil Nat.sub_0_r !shift_loc_0.
      iExists (owner +ₗ 32). iSplit; first by rewrite val_to_of_loc. iFrame "Hmin".
      iIntros "Hmin". iApply (reserved_storage_ok _ _ (owner +ₗ 32) with "Hroom").
      iIntros (data) "Hdata".
      by iApply (growth_prepared _ _ _ _ _ _ _ _ _ Hnz with "Hdrop Hheader Hmin Hback Hdata Hrelease").
  Qed.
End Storage.
