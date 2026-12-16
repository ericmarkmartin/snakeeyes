From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed.
From SnakeEyes.CPython Require Import IntegerCell UTF8FillBuffer BytesWriterRow
  BytesWriterFrame BytesWriterAllocate BytesWriterArea BytesWriterCleanup BytesWriter
  BytesResizeFrame BytesResizeRow BytesResizeStorage BytesResize.

Local Open Scope Z_scope.

Section Services.
  Context `{!refinedcG Σ}.
  Implicit Types (Err R : iProp Σ).

  Lemma writer_output_empty wr : writer_area wr -∗ writer_output wr [].
  Proof.
    iIntros "Harea".
    iDestruct (open_writer_area wr 0 ltac:(lia) with "Harea") as "[Hroom Hnext]".
    iPoseProof (writer_filled_empty with "Hroom") as "Hempty". by iApply "Hnext".
  Qed.

  (* Initial reservation of any representable size. Growth happens
     before the first write, therefore the preserved prefix is empty. *)
  Theorem wp_writer_storage e w wr v n Err R :
    val_to_Z v i64 = Some (Z.of_nat n) ->
    writer_entries e w -∗ writer_initial wr -∗ writer_services e w n Err R -∗
    WP call_index (we_alloc w) wr v {{ reserved_storage e wr n Err R }}.
  Proof.
    iIntros (Hv) "Hentries Hinit Hservices".
    rewrite /writer_services. case_bool_decide as Hsize.
    - iPoseProof (wp_writer_buffer _ _ _ _ _ Hv Hsize with "Hentries Hinit") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[-> [Hroom Hresume]]".
      iApply (reserved_storage_ok with "Hroom"). iIntros (data) "Hdata".
      by iApply ("Hresume" with "Hdata Hservices").
    - iDestruct "Hentries" as "(_ & _ & Halloc & Hprepare & _)".
      iDestruct "Hservices" as (g) "[#Hg Hreq]".
      iApply (wp__PyBytesWriter_Alloc _ _ _ _ _ _ _ Hv ltac:(lia)
        with "Halloc Hprepare Hinit").
      iIntros "Hfixed Hsmall Harea".
      have [_ Hrange] := val_to_Z_in_range _ _ _ Hv.
      rewrite /prepare_effect Z.add_0_l bool_decide_false; last lia.
      rewrite bool_decide_true; last lia.
      iIntros (amount Hv') "[Hcap Hmin]".
      iPoseProof (writer_output_empty with "Harea") as "Hempty".
      iPoseProof (wp__PyBytesWriter_Resize e w g wr amount n [] Err _ Hv' ltac:(simpl; lia)
        with "Hg Hfixed Hsmall Hcap Hempty Hreq") as "Hcall".
      rewrite /writer_end length_nil shift_loc_0.
      iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
      by iApply (grown_storage with "Hg Hmin Hresult").
  Qed.
End Services.
