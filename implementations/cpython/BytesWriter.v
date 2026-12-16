From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Unary.
From SnakeEyes.CPython Require Import BufferStorage MemSetModel UTF8FillFrame UTF8FillBuffer
  UTF8FillKnown BytesWriterCode BytesWriterRow BytesWriterFrame BytesWriterInit
  BytesWriterAllocate BytesWriterCleanup BytesWriterArea.

Local Open Scope Z_scope.

Record writer_env := WriterEnv {
  we_init : loc; we_zero : loc; we_alloc : loc; we_prepare : loc;
  we_resize : loc; we_dec : loc
}.

Definition prepare_entry e w := PrepareEnv (fe_nomem e) (fe_drop e) (we_resize w).

Section Service.
  Context `{!refinedcG Σ}.
  Variable e : fill_env.
  Variable w : writer_env.

  Definition writer_entries :=
    (fntbl_entry (we_init w) (impl__PyBytesWriter_Init (we_zero w)) ∗
      fntbl_entry (we_zero w) memset_body ∗
      fntbl_entry (we_alloc w) (impl__PyBytesWriter_Alloc (we_prepare w)) ∗
      fntbl_entry (we_prepare w) (prepare_body (prepare_entry e w)) ∗
      fntbl_entry (fe_drop e) (impl__PyBytesWriter_Dealloc (we_dec w)))%I.

  (* Only the requested bytes go to the encoder. Returning the
     populated prefix and unused suffix closes the scratch frame
     through the extracted deallocator after the outer cache copy. *)
  Definition encoder_space wr n :=
    (byte_block (small_start wr) n ∗
      ∀ bytes Err R, writer_filled (small_start wr) n bytes -∗ R -∗
        prepared_bytes e bytes Err R wr (val_of_loc (writer_end wr WriterSmall bytes)))%I.

  Lemma wp_writer_initial wr :
    writer_entries -∗ writer_slot wr -∗ WP call_ptr (we_init w) wr {{ _, writer_initial wr }}.
  Proof.
    iIntros "(Hinit & Hzero & _) Hslot". by iApply (wp_init_bytes with "Hinit Hzero Hslot").
  Qed.

  Theorem wp_writer_buffer wr v n :
    val_to_Z v i64 = Some (Z.of_nat n) -> (n ≤ 512)%nat ->
    writer_entries -∗ writer_initial wr -∗
    WP call_index (we_alloc w) wr v {{ r, ⌜r = val_of_loc (small_start wr)⌝ ∗ encoder_space wr n }}.
  Proof.
    iIntros (Hv Hn) "(_ & _ & Halloc & Hprep & Hdrop) Hinit".
    iPoseProof (wp_writer_small _ _ _ _ _ _ Hv ltac:(lia) with "Halloc Hprep Hinit") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v') "($ & Hheader & Harea)".
    iDestruct (open_writer_area _ _ Hn with "Harea") as "[$ Hclose]".
    iIntros (bytes Err R) "Hdata HR".
    by iApply (prepared_small with "Hdrop Hheader (Hclose Hdata) HR").
  Qed.
End Service.
