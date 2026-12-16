From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells ASCIIMask MemCopyModel
  ByteArrayNewCopy ByteArrayNewRow ByteArrayCopyLoan ByteArrayConcatFrame
  ByteArrayConcatRelease ByteArrayConcatDone ByteArrayConcatSpan ByteArrayConcatCopies
  ByteArrayConcatTest.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Output.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (xs ys : list byte) (Φ : val -> iProp Σ) (n m : nat).

  Definition ac_args s := (ac_a s ↦|void*| ∗ ac_b s ↦|void*|)%I.

  (* A successful constructor initialized the trailing NUL, even on
     the nonempty path where payload bytes are still uninitialized.
     Read source spans only after allocation, and return both of them
     before the first release. *)
  Definition ac_fill e s p n m (Q : iProp Σ) :=
    (if decide (n + m = 0)%nat then
      copied_array token p [] -∗ ac_done e s Q
    else ∃ first second xs ys, ⌜length xs = n ∧ length ys = m⌝ ∗
      fntbl_entry (ac_copy e) memcpy_body ∗ ac_span (ac_va s) first xs ∗ ac_span (ac_vb s) second ys ∗
      (copied_array token p (xs ++ ys) -∗ ac_span (ac_va s) first xs -∗
        ac_span (ac_vb s) second ys -∗ ac_done e s Q))%I.

  Definition ac_ready e s p n m Q :=
    (array_row token p (n + m) None ∗ ac_fill e s p n m Q)%I.

  Lemma wps_ac_complete e s p Φ :
    ac_args s -∗ pointer_word (ac_result s) p -∗ ac_done e s (Φ (val_of_loc p)) -∗
    WPs Goto "#3" {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "[Ha Hb] [%Hc Hc] Hdone". ac_jump.
    iApply (wps_ac_done with "[Ha Hb Hc] Hdone"). rewrite /ac_locals.
    iFrame. iPureIntro. split; first done. by rewrite val_to_of_loc.
  Qed.

  Lemma wps_ac_ready e s p n m Φ :
    p ≠ NULL_loc -> ac_args s -∗ ac_result s ↦|void*| -∗
    ac_ready e s p n m (Φ (val_of_loc p)) -∗
    WPs (Val (ac_result s) <-{PtrOp} Val p;
      if{IntOp i32, Some "#3"}: ac_test (ac_result s) then Goto "#10" else Goto "#11")
      {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros (Hp) "Hargs Hd [Hrow Hfill]".
    iDestruct "Hrow" as (base) "((Hsize & Halloc & Hbase & Hstart & [#Hb Hexports]) & Hbuffer)".
    iEval (rewrite /array_buffer) in "Hbuffer". iEval (rewrite /ac_fill) in "Hfill".
    destruct (decide (n + m = 0)%nat) as [Hz|Hnz].
    - iDestruct "Hbuffer" as %->.
      iApply (wps_ac_present _ _ _ _ _ _ _ _ Hp with "Hb [] Hd Hbase");
        first iApply wp_if_precond_null.
      iIntros "Hd Hbase". rewrite bool_decide_false; last naive_solver. ac_jump.
      iApply (wps_ac_complete with "Hargs Hd"). iApply "Hfill".
      rewrite /copied_array /array_row /array_buffer /=. iExists NULL_loc.
      rewrite Hz. by iFrame "Hsize Halloc Hbase Hstart Hb Hexports".
    - iDestruct "Hbuffer" as "(%Hbase & Htoken & Hraw & Hnul)".
      iAssert (loc_in_bounds base 0) as "#Hdest".
      { iDestruct "Hraw" as (old) "[_ Hraw]". by iApply heap_mapsto_loc_in_bounds_0. }
      iApply (wps_ac_present _ _ _ _ _ _ _ _ Hp with "Hb [] Hd Hbase");
        first by iApply wp_if_precond_alloc.
      iIntros "Hd Hbase". rewrite (bool_decide_true _ Hbase).
      iDestruct "Hfill" as (first second xs ys [<- <-]) "(Hcopy & Hleft & Hright & Hnext)".
      iApply (wps_ac_copies with "Hcopy Hb Hd Hbase [Hraw] Hleft Hright");
        first by rewrite length_app.
      iIntros "Hd Hbase Hraw Hleft Hright". iApply (wps_ac_complete with "Hargs Hd").
      iApply ("Hnext" with "[-Hleft Hright] Hleft Hright").
      rewrite /copied_array /array_row length_app. iExists base.
      rewrite /array_buffer decide_False //. by iFrame "Hsize Halloc Hbase Hstart Hb Hexports Htoken Hraw Hnul".
  Qed.
End Output.
