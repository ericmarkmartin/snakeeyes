From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import BufferStorage IntegerCell UnicodeAllocation UTF8FillFrame
  UTF8FillBuffer UTF8FillKnown BytesWriterCode BytesWriterRow BytesWriterFrame
  BytesWriterAllocate BytesWriterArea BytesWriter Latin1Bytes Latin1Branch Latin1Size.

Local Open Scope Z_scope.

Section Output.
  Context `{!refinedcG Σ}.
  Implicit Types (P : val -> iProp Σ).

  Definition latin_space data P :=
    unicode_space (P (val_of_loc NULL_loc))
      (λ p, byte_block p (latin_reservation data) ∗
        (writer_filled p (latin_reservation data) (latin_utf8 data) -∗
          P (val_of_loc (latin_after p (latin_utf8 data)))))%I.

  Definition latin_request w wr data P :=
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (latin_reservation data))⌝ -∗
      writer_initial wr -∗ WP call_index (we_alloc w) wr v {{ latin_space data P }})%I.

  (* The public allocation and preparation bodies reduce larger
     requests to the _Resize call and a final min_size update. *)
  Lemma latin_from_prepare e w wr data P :
    writer_entries e w -∗
    (writer_fixed wr -∗ integer_field (wr +ₗ 32) i32 1 -∗ writer_area wr -∗
      prepare_effect (prepare_entry e w) wr (small_start wr) 512 0
        (Z.of_nat (latin_reservation data)) (latin_space data P)) -∗
    latin_request w wr data P.
  Proof.
    iIntros "(_ & _ & Halloc & Hprepare & _) Hnext". iIntros (v Hv) "Hinit".
    by iApply (wp__PyBytesWriter_Alloc _ _ _ _ _ _ _ Hv ltac:(lia)
      with "Halloc Hprepare Hinit Hnext").
  Qed.

  Definition latin_complete e wr data (v : val) :=
    (⌜v = val_of_loc (writer_end wr WriterSmall (latin_utf8 data))⌝ ∗
      ∀ Err R, R -∗ prepared_bytes e (latin_utf8 data) Err R wr v)%I.

  (* The small-array proof leaves no allocation or release call
     outstanding, even if the last output byte exactly fills it. *)
  Lemma latin_small_request e w wr data :
    (length data ≤ 256)%nat ->
    writer_entries e w -∗ latin_request w wr data (latin_complete e wr data).
  Proof.
    iIntros (Hn) "Hentries". iIntros (v Hv) "Hinit".
    have Hsize : (latin_reservation data ≤ 512)%nat by rewrite /latin_reservation; lia.
    iPoseProof (wp_writer_buffer _ _ _ _ _ Hv Hsize with "Hentries Hinit") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[-> [Hroom Hclose]]".
    iAssert (loc_in_bounds (small_start wr) 0) as "#Hb".
    { iDestruct "Hroom" as (raw Hraw) "Hraw". by iApply heap_mapsto_loc_in_bounds_0. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
    iRight. iExists (small_start wr). iSplit.
    { iPureIntro. split; first done. intros Heq. by rewrite Heq in Hid. }
    iSplitR; first by iApply wp_if_precond_alloc.
    iFrame "Hroom". iIntros "Hdata". iSplit; first done.
    iIntros (Err R) "HR". by iApply ("Hclose" with "Hdata HR").
  Qed.
End Output.
