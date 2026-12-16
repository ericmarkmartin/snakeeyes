From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed Memory.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell BufferStorage
  UnicodeAllocation UTF8FillFrame UTF8FillBuffer BytesWriterRow BytesWriterCleanup
  BytesWriterArea BytesResizeFrame.

Local Open Scope Z_scope.

Section Row.
  Context `{!refinedcG Σ}.

  Definition growth_flags wr :=
    (integer_field (wr +ₗ 24) i32 0 ∗ integer_field (wr +ₗ 28) i32 0)%I.

  Definition growth_header wr path cap :=
    (writer_fields wr path ∗ integer_field (wr +ₗ 8) i64 cap ∗ growth_flags wr)%I.

  Definition growth_null wr :=
    (∃ raw, ⌜has_layout_loc wr void* ∧ val_to_loc raw = Some NULL_loc⌝ ∗ wr ↦ raw)%I.

  (* _Prepare keeps ownership of min_size across the _Resize call. *)
  Lemma growth_open wr :
    writer_fixed wr -∗ integer_field (wr +ₗ 32) i32 1 -∗
    integer_field (wr +ₗ 8) i64 512 -∗
    wr ↦|void*| ∗ growth_header wr WriterSmall 512.
  Proof.
    iIntros "(%Ha & #Hb & Hp & Hmisc) Hsmall Hcap".
    have Harray : has_layout_loc (wr +ₗ 24) (it_layout i32).
    { eapply has_layout_loc_trans; first exact (has_layout_ly_offset wr 24 _ Ha).
      change (2 ≤ 3)%nat. lia. }
    have Hover : has_layout_loc (wr +ₗ 28) (it_layout i32).
    { have HH := has_layout_ly_offset (wr +ₗ 24) 4 (it_layout i32) Harray.
      by rewrite shift_loc_assoc in HH. }
    iSplitL "Hp". { iExists NULL_bytes. by iFrame. }
    have Hz : replicate 8 zero_byte = (replicate 4 zero_byte ++ replicate 4 zero_byte)%list by done.
    rewrite /growth_header /writer_fields /growth_flags.
    iFrame "Hsmall Hcap Hb".
    iEval (rewrite Hz heap_mapsto_app shift_loc_assoc) in "Hmisc".
    iDestruct "Hmisc" as "[Harray Hover]". iSplitL "Harray".
    - iSplit; first done. iExists (replicate 4 zero_byte). by iFrame.
    - iSplit; first done. iExists (replicate 4 zero_byte). by iFrame.
  Qed.

  Definition growth_owner owner t :=
    (loc_in_bounds owner 40 ∗ pointer_word (owner +ₗ 8) t)%I.

  (* The allocation itself stays separate. Its continuation may
     retain the bytes object allocation and its sole reference. *)
  Definition growth_request g n (Err : iProp Σ) (R : loc -> loc -> iProp Σ) :=
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat n)⌝ -∗
      WP call_index (ge_new_bytes g) NULL_loc v {{ unicode_space Err
        (λ owner, ∃ t, growth_owner owner t ∗ byte_block (owner +ₗ 32) n ∗ R owner t)%I }})%I.

  Definition growth_result wr n data (Err : iProp Σ) (R : loc -> loc -> iProp Σ) (v : val) :=
    (writer_output wr data ∗
      ((⌜v = val_of_loc NULL_loc⌝ ∗ growth_header wr WriterSmall 512 ∗ growth_null wr ∗ Err) ∨
        ∃ owner t, ⌜v = val_of_loc (writer_end wr (WriterPrivate owner t) data) ∧ owner ≠ NULL_loc⌝ ∗
          growth_header wr (WriterPrivate owner t) (Z.of_nat n) ∗
          writer_filled (owner +ₗ 32) n data ∗ R owner t))%I.

  Lemma growth_close wr cap minimum flag raw :
    has_layout_loc wr void* -> has_layout_val raw void* ->
    wr ↦ raw -∗ writer_capacity wr cap minimum -∗ growth_flags wr -∗
    integer_field (wr +ₗ 32) i32 flag -∗ writer_area wr -∗ writer_slot wr.
  Proof.
    iIntros (Ha Hraw) "Hp [Hcap Hmin] [Harray Hover] Hsmall (%buf & %pad & %Hlength & Hbuf & Hpad)".
    destruct Hlength as [Hbuf Hpad].
    iDestruct "Hcap" as "(_ & %c & %Hc & Hcap)".
    iDestruct "Hmin" as "(_ & %m & %Hm & Hmin)".
    iDestruct "Harray" as "(_ & %a & %Ha' & Harray)".
    iDestruct "Hover" as "(_ & %o & %Ho & Hover)".
    iDestruct "Hsmall" as "(_ & %s & %Hs & Hsmall)".
    have Hlen := val_to_Z_length.
    unfold has_layout_val in Hraw.
    iExists (raw ++ c ++ m ++ a ++ o ++ s ++ buf ++ pad)%list.
    iSplit.
    { iPureIntro. rewrite /has_layout_val !length_app Hraw (Hlen _ _ _ Hc) (Hlen _ _ _ Hm)
        (Hlen _ _ _ Ha') (Hlen _ _ _ Ho) (Hlen _ _ _ Hs) Hbuf Hpad. done. }
    iSplit; first done. rewrite !heap_mapsto_app Hraw (Hlen _ _ _ Hc) (Hlen _ _ _ Hm)
      (Hlen _ _ _ Ha') (Hlen _ _ _ Ho) (Hlen _ _ _ Hs) Hbuf !shift_loc_assoc.
    by iFrame.
  Qed.
End Row.
