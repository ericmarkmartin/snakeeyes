From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells BufferStorage BufferMethods
  Thread ReferenceWrappers UnicodeAllocation UTF8FillBuffer BytesWriterDrop BytesWriterCleanup
  BytesResizeCode BytesResizeFrame BytesResizeRow BytesResizeString
  BytesResizeTransfer BytesResizeFailure.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Store.
  Context `{!refinedcG Σ}.

  Lemma wp_growth_observe P addr wr raw p (Φ : val -> iProp Σ) :
    has_layout_loc wr void* -> val_to_loc raw = Some p ->
    reads_ptr P addr wr -∗ P -∗ wr ↦ raw -∗
    (P -∗ wr ↦ raw -∗ Φ raw) -∗ WP (use{PtrOp} addr)%E {{ Φ }}.
  Proof.
    iIntros (Ha Hv) "#Hread HP Hraw Hnext". wp_bind.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_reference_load _ _ _ _ Ha Hv with "Hraw"). iIntros "Hraw".
    by iApply ("Hnext" with "HP Hraw").
  Qed.

  Lemma growth_value Err K v :
    unicode_space Err K v -∗ ⌜is_Some (val_to_loc v)⌝.
  Proof.
    iIntros "[[%Hv _]|(%p & %Hp & _)]".
    - iPureIntro. by eexists.
    - destruct Hp as [-> _]. iPureIntro. eexists. apply val_to_of_loc.
  Qed.

  Lemma wps_growth_store e w g f wr n data Err R v :
    (length data ≤ n)%nat -> growth_entries e w g -∗
    growth_locals f wr (Z.of_nat n) (Z.of_nat (length data)) -∗
    growth_header wr WriterSmall 512 -∗ wr ↦|void*| -∗ writer_output wr data -∗
    unicode_space Err (λ owner, ∃ t, growth_owner owner t ∗ byte_block (owner +ₗ 32) n ∗ R owner t)%I v -∗
    WPs (Val wr <-{PtrOp} Val v; Goto "#11")
      {{ growth_blocks e g f, growth_post f (growth_result wr n data Err R) }}.
  Proof.
    iIntros (Hlen) "Hentries [Ha Hlocals] Hheader Hp Hsrc Hspace".
    iAssert (loc_in_bounds wr 552) as "#Hb".
    { iDestruct "Hheader" as "[(#Hb & _) _]". done. }
    iPoseProof (resize_member (gf_writer f) wr "buffer" ltac:(by eexists) with "Hb") as "#Hread".
    have Heq : wr at{struct_bytes_writer}ₗ "buffer" = wr.
    { change (wr +ₗ 0 = wr). by rewrite shift_loc_0. }
    iEval (rewrite Heq) in "Hread".
    iDestruct (growth_value with "Hspace") as %Hv.
    iApply (wps_store _ _ _ PtrOp with "Hp"); first exact (val_to_loc_length v Hv).
    iIntros (Halign) "Hp". writer_jump. wps_bind. iApply wp_left_operand.
    destruct Hv as [p Hv].
    iApply (wp_growth_observe _ _ _ _ _ _ Halign Hv with "Hread Ha Hp"). iIntros "Ha Hp".
    iDestruct "Hspace" as "[[%Hnull Herr]|(%owner & %Howner & Htest & %t & Hobj & Hdst & HR)]".
    - iApply (wp_is_null _ _ Hnull). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_growth_failure with "Hentries [$Ha $Hlocals] Hheader [Hp] Hsrc Herr").
      iExists v. by iFrame.
    - destruct Howner as [-> Hnz].
      iApply (wp_pointer_null with "Htest"). rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_growth_have_bytes e w g f wr n data owner t Err R Hlen Hnz with
        "Hentries [$Ha $Hlocals] Hheader [Hp Hobj] Hsrc Hdst HR").
      iSplitR "Hobj"; last done. by iFrame.
  Qed.
End Store.
