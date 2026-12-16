From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory BufferLayout.
From SnakeEyes.CPython Require Import BufferStorage ReserveCells IntegerCell GCHeader
  GCReference Immortal CountWord InitVar ObjectBlank ASCIIMask ByteArrayExports
  ByteArrayNewStorage ByteArrayNewCopy ByteArrayNewRow.

Local Open Scope Z_scope.

Definition array_data_length n (data : option (list byte)) :=
  match data with Some bs => length bs = n | None => True end.

Section Blocks.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition array_unused p :=
    (size_space p ∗ (p +ₗ 24) ↦|it_layout i64| ∗ (p +ₗ 40) ↦|void*|)%I.

  Lemma unused_array_record p n alloc base :
    array_record p n alloc base -∗
    array_unused p ∗ pointer_cell (p +ₗ 32) base ∗ array_exports p 0.
  Proof.
    iIntros "(Hsize & Halloc & [%Hl Hdata] & Hstart & $)".
    iPoseProof (close_size_space with "Hsize") as "$".
    iPoseProof (forget_integer with "Halloc") as "$".
    iPoseProof (forget_word with "Hstart") as "$".
    iExists (val_of_loc base). iFrame. by rewrite val_to_of_loc.
  Qed.

  Lemma close_array_tail p base :
    array_unused p -∗ pointer_cell (p +ₗ 32) base -∗ array_exports p 0 -∗ array_blank p.
  Proof.
    iIntros "($ & $ & $) Hdata [$ Hexports]".
    iPoseProof (cell_space with "Hdata") as "$". by iApply forget_integer.
  Qed.

  Lemma array_block_ticket d p n :
    token d p n -∗ byte_block p n -∗ ∃ data, owned_block token d p data.
  Proof. iIntros "Hticket (%data & <- & Hdata)". iExists data. by iFrame. Qed.

  Lemma close_array_object p t :
    has_layout_loc p void* -> token ObjectDomain p 56 -∗
    full_count p 0 1 -∗ type_word p t -∗ array_blank p -∗
    ∃ data, owned_block token ObjectDomain p data.
  Proof.
    iIntros (Hp) "Hticket Hcount Htype Hblank".
    iPoseProof (close_count_space with "Hcount") as "[_ Hcount]".
    iPoseProof (close_type_space with "Htype") as "[_ Htype]".
    iApply (array_block_ticket with "Hticket").
    rewrite (split_block p 56 8 ltac:(lia)) (split_block _ 48 8 ltac:(lia)) shift_loc_assoc.
    iEval (rewrite block_layout) in "Hcount Htype".
    iDestruct "Hcount" as "[_ $]". iDestruct "Htype" as "[_ $]".
    iEval (rewrite -(array_tail p Hp)) in "Hblank". by iDestruct "Hblank" as "[_ $]".
  Qed.

  Lemma close_array_buffer base n data :
    array_data_length n data -> (0 < n)%nat ->
    array_buffer token base n data -∗ ∃ raw, owned_block token MemDomain base raw.
  Proof.
    iIntros (Hlen Hpos) "Hbuffer".
    iEval (rewrite /array_buffer decide_False; last lia) in "Hbuffer".
    iDestruct "Hbuffer" as "(_ & Hticket & Hdata & Hzero)".
    iApply (array_block_ticket with "Hticket").
    have Htail : (S n - n)%nat = 1%nat by lia.
    rewrite (split_block base (S n) n ltac:(lia)) Htail. iSplitL "Hdata".
    - destruct data as [bs|]; last done. iExists (scan_bytes bs). iFrame.
      by rewrite /scan_bytes length_fmap.
    - iExists [zero_byte]. by iFrame.
  Qed.
End Blocks.
