From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringBuffers.
From SnakeEyes.CAPI Require Import Stack Ssize Branch StringBuffers.
From SnakeEyes.CPython Require Import IntegerCell Payload TruthOps UTF8ViewRead.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition view_written `{!refinedcG Σ} q old size :=
  size_out q old (if available old then Some size else None).

Definition view_error := UnOp (CastOp (IntOp i64)) (IntOp i32)
  (UnOp NegOp (IntOp i32) (i2v 1 i32)).

Section Slot.
  Context `{!refinedcG Σ}.

  Lemma read_view_error (P : iProp Σ) : ⊢ reads_size P view_error (-1).
  Proof.
    iIntros "!>" (Φ) "HP Hnext". rewrite /view_error. iApply wp_operand.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_integer_cast _ _ (-1)); [done|done|].
    iIntros (v Hv). by iApply ("Hnext" with "[] HP").
  Qed.

  Lemma read_view_size e a p k size :
    has_layout_loc a void* -> view_entries e -∗
    reads_size (a ↦ val_of_loc p ∗ view_meta p k size)
      (Call (Val (view_length e)) [use{PtrOp} (Val a)]%E) size.
  Proof.
    iIntros (Ha) "#Hentries !>". iIntros (Φ) "[Ha Hmeta] Hnext".
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_PyUnicode_UTF8_LENGTH with "Hentries Hmeta") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hmeta]".
    by iApply ("Hnext" with "[] [$Ha $Hmeta]").
  Qed.

  (* The two error branches and the success branch all have the same
     optional write. For NULL no size expression is evaluated. *)
  Lemma wps_view_slot P e n b q old yes no join (Q : gmap string stmt) Φ :
    has_layout_loc b void* ->
    Q !! yes = Some ((!{PtrOp} (Val b)) <-{IntOp i64} e; Goto join)%E ->
    Q !! no = Some (Goto join) ->
    reads_size P e n -∗ P -∗ b ↦ val_of_loc q -∗ size_out q old None -∗
    (P -∗ b ↦|void*| -∗ view_written q old n -∗ WPs Goto join {{ Q, Φ }}) -∗
    WPs (if{PtrOp, Some join}: use{PtrOp} (Val b)
      then Goto yes else Goto no) {{ Q, Φ }}.
  Proof.
    iIntros (Hb Hyes Hno) "#Hread HP Hb Hslot Hnext".
    wps_bind. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    destruct old as [v|].
    - iPoseProof (output_layout with "Hslot") as "Hslot".
      iDestruct "Hslot" as (bytes Hly Hq) "Hq".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hq") as "#Hbound".
      iDestruct (loc_in_bounds_has_alloc_id with "Hbound") as %[id Hid].
      iApply (wps_if_ptr _ _ _ _ _ q _ (val_to_of_loc q) with "[]").
      { by iApply wp_if_precond_alloc. }
      rewrite bool_decide_true; last by intros ->.
      iApply (wps_goto _ _ _ _ Hyes). iNext. wps_bind.
      iApply ("Hread" with "HP"). iIntros (r Hr) "HP". wps_bind.
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wps_set_integer _ _ _ _ _ _ _ Hr with "[Hq]").
      { iExists bytes. by iFrame. }
      iIntros "(%Hq' & %u & %Hu & Hq)".
      iApply ("Hnext" with "HP [Hb] [Hq]"); first by iApply (forget_pointer with "Hb").
      iExists u. by iFrame.
    - iDestruct "Hslot" as %[-> _].
      iApply (wps_if_ptr _ _ _ _ _ _ _ (val_to_of_loc NULL_loc) with "[]").
      { iApply wp_if_precond_null. }
      rewrite bool_decide_false; last by intros H; apply H. iApply (wps_goto _ _ _ _ Hno). iNext.
      iApply ("Hnext" with "HP [Hb] [//]"). by iApply (forget_pointer with "Hb").
  Qed.
End Slot.
