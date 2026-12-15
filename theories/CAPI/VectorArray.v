From caesium Require Import proofmode.
From iris.bi.lib Require Import fractional.
From SnakeEyes.Runtime Require Import VectorCall.
From SnakeEyes.CAPI Require Import PointerArray.

Section Storage.
  Context `{!refinedcG Σ}.
  Implicit Types (p x old : loc) (xs : list loc) (q : Qp).

  (* The prefix holds a saved pointer representation, possibly NULL.
     No right to use the pointee follows from holding the cell. *)
  Definition before p old :=
    pointer_array (p offset{void*}ₗ (-1)) 1 [old].

  Definition cells kind p q (scratch : option loc) xs : iProp Σ :=
    match scratch, kind with
    | None, _ => pointer_array p q xs
    | Some old, FunctionEntry => (before p old ∗ pointer_array p q xs)%I
    | Some old, MethodEntry =>
        match xs with
        | [] => False%I
        | x :: rest => (⌜old = x⌝ ∗ pointer_array p 1 [x] ∗
                       pointer_array (p offset{void*}ₗ 1) q rest)%I
        end
    end.

  Lemma direct_area p old q xs :
    cells FunctionEntry p q (Some old) xs ⊣⊢
    before p old ∗ pointer_array p q xs.
  Proof. done. Qed.

  Lemma method_skips_receiver (offset : bool) p x q xs :
    let saved := if offset then Some x else None in
    cells MethodEntry p q saved (x :: xs) ⊣⊢
      (if offset then emp else pointer_array p q [x]) ∗
      cells FunctionEntry (p offset{void*}ₗ 1) q saved xs.
  Proof.
    destruct offset; simpl.
    - rewrite /before offset_loc_offset_loc offset_loc_0 left_id. iSplit; [iIntros "[_ $]"|iIntros "$"; done].
    - by rewrite right_id assoc.
  Qed.

  Lemma loan_array p q xs :
    (q ≤ 1)%Qp ->
    pointer_array p 1 xs -∗
    pointer_array p q xs ∗ (pointer_array p q xs -∗ pointer_array p 1 xs).
  Proof.
    intros Hq. apply Qp.le_lteq in Hq. destruct Hq as [Hlt| ->].
    - destruct (proj1 (Qp.lt_sum _ _) Hlt) as [r Heq].
      rewrite Heq. iIntros "[$ Hrest] H". iCombine "H Hrest" as "H". done.
    - iIntros "$ H". done.
  Qed.

  (* Unbound dispatch must clear the offset flag. In particular no
     ownership of the cell before p occurs anywhere in this rule. *)
  Lemma method_keeps_receiver (offset : bool) p x q xs :
    let saved := if offset then Some x else None in
    (q ≤ 1)%Qp ->
    cells MethodEntry p q saved (x :: xs) -∗
    cells FunctionEntry p q None (x :: xs) ∗
      (cells FunctionEntry p q None (x :: xs) -∗ cells MethodEntry p q saved (x :: xs)).
  Proof.
    intros saved Hq. destruct offset; last by iIntros "$ H".
    iIntros "(_ & Hx & Hxs)".
    iDestruct (loan_array p q [x] Hq with "Hx") as "[Hx Hclose]".
    rewrite /saved /cells !pointer_array_cons !pointer_array_nil !right_id.
    iDestruct "Hx" as "[%Hp Hx]". iSplitL "Hx Hxs"; first by iFrame.
    iIntros "(_ & Hx & $)". iSplit; first done. iApply "Hclose". by iFrame.
  Qed.
End Storage.
