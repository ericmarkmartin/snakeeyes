From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory StringBuffers.
From SnakeEyes.CPython Require Import ReserveCells ASCIIMask UTF8ViewASCII
  ByteArrayView ByteArrayViewRow ByteArrayNewStorage ByteArrayNewCopy ByteArrayNewRow.

Local Open Scope Z_scope.

Section Loan.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (bs : list byte).

  Definition copied_array p bs := array_row token p (length bs) (Some bs).

  Lemma array_terminated k bs :
    k ↦ terminated bs ⊣⊢ k ↦ scan_bytes bs ∗ (k +ₗ length bs) ↦ [zero_byte].
  Proof.
    have Hz : [zero_byte] = i2v 0 u8 := terminated_scan [].
    by rewrite terminated_scan heap_mapsto_app /scan_bytes length_fmap Hz.
  Qed.

  (* A write through the borrowed view can replace any bytes of the
     same length. The base, ticket and terminator are retained. *)
  Lemma borrow_copied p empty bs :
    bs ≠ [] -> copied_array p bs -∗
    ∃ k, bytearray_fields p 1 empty k bs ∗ k ↦ terminated bs ∗
      (∀ changed, ⌜length changed = length bs⌝ -∗ bytearray_fields p 1 empty k changed -∗
        k ↦ terminated changed -∗ copied_array p changed).
  Proof.
    iIntros (Hbs) "(%base & (Hsize & Halloc & Hbase & [%Ha Hstart] & [#Hp Hexports]) & Hbuffer)".
    have Hpos : (0 < length bs)%nat by destruct bs; simpl; [done|lia].
    iEval (rewrite /array_buffer decide_False; last lia) in "Hbuffer".
    iDestruct "Hbuffer" as "(%Hnz & Hticket & Hdata & Hzero)". iExists base.
    iSplitL "Hsize Hstart".
    { rewrite /bytearray_fields /array_route decide_False; last lia. by iFrame "Hsize Hstart Hp". }
    iSplitL "Hdata Hzero"; first by rewrite array_terminated; iFrame.
    iIntros (changed Hlen) "[Hsize Hstart] Hdata".
    iEval (rewrite /array_route decide_False; last lia) in "Hstart".
    iDestruct "Hstart" as "(_ & %Hstart & Hptr)".
    iEval (rewrite array_terminated) in "Hdata". iDestruct "Hdata" as "[Hdata Hzero]".
    iExists base. iSplitL "Hsize Halloc Hbase Hptr Hexports".
    { iFrame "Hsize Hbase Hptr Hp Hexports". rewrite Hlen. by iFrame. }
    rewrite /array_buffer decide_False; last lia. iFrame "Hzero Hdata". rewrite Hlen. by iFrame.
  Qed.
End Loan.
