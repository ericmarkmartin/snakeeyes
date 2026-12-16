From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary.
From SnakeEyes.CPython Require Import ASCIIMask BufferStorage IntegerCell ReserveCells
  UTF8FillFrame UTF8FillBuffer UTF8FillResult UTF8FillKnown BytesWriterCode
  BytesWriterRow BytesWriterArea BytesWriterDrop BytesWriter BytesResizeRow.

Local Open Scope Z_scope.

Section Cleanup.
  Context `{!refinedcG Σ}.
  Implicit Types (R Err : iProp Σ).

  (* On failure _Resize has already called _Dealloc once. The
     outer cache writer calls it again after _Prepare updates the
     minimum. The buffer remains null throughout. *)
  Lemma growth_drop_null e dec wr n R :
    fntbl_entry (fe_drop e) (impl__PyBytesWriter_Dealloc dec) -∗
    growth_header wr WriterSmall 512 -∗ integer_field (wr +ₗ 16) i64 n -∗
    growth_null wr -∗ writer_area wr -∗ R -∗ writer_cleanup e wr R.
  Proof.
    iIntros "Hdrop [(#Hb & Hsmall & _) [Hcap Hflags]] Hmin (%raw & %Hnull & Hp) Harea HR".
    destruct Hnull as [Ha Hv].
    iApply (wp__PyBytesWriter_Dealloc _ _ _ _ _ _ Ha Hv with "Hdrop Hb [] Hp").
    - iApply wp_if_precond_null.
    - rewrite /writer_release bool_decide_false; last naive_solver.
      iIntros "Hp". iFrame "HR".
      iApply (growth_close _ _ _ _ _ Ha with "Hp [$Hcap $Hmin] Hflags Hsmall Harea").
      exact (val_to_loc_length raw (ex_intro _ _ Hv)).
  Qed.

  Definition growth_release w n R owner t :=
    (growth_owner owner t -∗ byte_block (owner +ₗ 32) n -∗
      WP call_ptr (we_dec w) owner {{ _, R }})%I.

  Lemma growth_drop_owner e w wr owner t n R :
    owner ≠ NULL_loc -> fntbl_entry (fe_drop e) (impl__PyBytesWriter_Dealloc (we_dec w)) -∗
    growth_header wr (WriterPrivate owner t) (Z.of_nat n) -∗
    integer_field (wr +ₗ 16) i64 (Z.of_nat n) -∗ writer_area wr -∗
    byte_block (owner +ₗ 32) n -∗ growth_release w n R owner t -∗ writer_cleanup e wr R.
  Proof.
    iIntros (Hnz) "Hdrop [(#Hb & Hsmall & [%Ha Hp] & #Hbound & Htype) [Hcap Hflags]]
      Hmin Harea Hbytes Hrelease".
    iApply (wp__PyBytesWriter_Dealloc _ _ _ _ _ _ Ha (val_to_of_loc owner) with "Hdrop Hb [] Hp").
    - iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hbound"). lia.
    - rewrite /writer_release bool_decide_true; last done. iIntros "Hp".
      iPoseProof (growth_close _ _ _ _ _ Ha (val_of_loc_n_length _ _) with
        "Hp [$Hcap $Hmin] Hflags Hsmall Harea") as "Hslot".
      iApply (wp_wand with "(Hrelease [$Hbound $Htype] Hbytes)"). by iIntros (v) "$".
  Qed.

  (* The bytes object remains live until the cache copy is complete.
     Only the initialized prefix goes to the caller. The full
     allocation is returned to the release service on close. *)
  Lemma growth_prepared e w wr owner t n data Err R :
    owner ≠ NULL_loc -> fntbl_entry (fe_drop e) (impl__PyBytesWriter_Dealloc (we_dec w)) -∗
    growth_header wr (WriterPrivate owner t) (Z.of_nat n) -∗
    integer_field (wr +ₗ 16) i64 (Z.of_nat n) -∗ writer_area wr -∗
    writer_filled (owner +ₗ 32) n data -∗ growth_release w n R owner t -∗
    prepared_bytes e data Err R wr (val_of_loc (writer_end wr (WriterPrivate owner t) data)).
  Proof.
    iIntros (Hnz) "Hdrop [Hfields Hrest] Hmin Harea (%Hn & Hdata & Htail) Hrelease".
    iRight. iExists (WriterPrivate owner t). iSplit; first done.
    iSplitL "Hfields Hdata"; first by iFrame. iIntros "[Hfields Hdata]".
    iApply (growth_drop_owner _ _ _ _ _ _ _ Hnz with "Hdrop [$Hfields $Hrest] Hmin Harea
      [Hdata Htail] Hrelease").
    rewrite (split_block _ _ _ Hn). iFrame "Htail". iExists (scan_bytes data).
    iFrame "Hdata". by rewrite /scan_bytes length_fmap.
  Qed.
End Cleanup.
