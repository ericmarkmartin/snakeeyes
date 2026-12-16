From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import ReservePool ByteArrayNewHeader ByteArrayCopyLoan
  ByteArrayConcatModel.

Local Open Scope Z_scope.

Section Size.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Obtain the signed length and non-null address from the actual
     size word. No bound on the sum is required before either export. *)
  Lemma copied_array_size p bs :
    copied_array token p bs -∗ ⌜p.2 ≠ 0 ∧ Z.of_nat (length bs) ≤ max_int i64⌝.
  Proof.
    iIntros "(%base & ((#Hp & _ & %v & %Hv & _) & _) & _)".
    iDestruct (loc_in_bounds_ptr_in_range with "Hp") as %[Hlo _].
    change (1 ≤ p.2) in Hlo. iPureIntro. split; first lia.
    exact (proj2 (val_to_Z_in_range _ _ _ Hv)).
  Qed.
End Size.

Section Products.
  Context `{!refinedcG Σ, !ghost_mapG Σ nat (list byte)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable η : gname.

  Definition ac_log w := ghost_map_auth η 1 (ac_saved w).

  (* One exclusive fragment per returned object, discharged together
     with the private allocation on the final decrement. *)
  Definition ac_private u p obj : iProp Σ :=
    match obj with
    | ACInput _ => False
    | ACProduct i => ∃ bs, i ↪[η] bs ∗ array_owned token u p ∗ copied_array token p bs
    end.

  Lemma ac_log_insert u p xs a b w :
    let bs := ac_image xs a b w in
    ac_log w -∗ array_owned token u p -∗ copied_array token p (bs ++ bs) ==∗
      ac_log (ac_accept xs a b w) ∗ ac_private u p (ACProduct (ac_fresh w)).
  Proof.
    intros bs. iIntros "Hlog Howner Hdata".
    iMod (ghost_map_insert _ (bs ++ bs) (ac_unused_id w) with "Hlog")
      as "[Hlog Hreceipt]". iModIntro.
    iSplitL "Hlog"; first done. iExists (bs ++ bs). by iFrame.
  Qed.

  Lemma ac_private_row u p i w :
    ac_log w -∗ ac_private u p (ACProduct i) -∗
    ∃ bs, ⌜ac_saved w !! i = Some bs⌝ ∗ ac_log w ∗ array_owned token u p ∗
      copied_array token p bs ∗
      (array_owned token u p -∗ copied_array token p bs -∗ ac_private u p (ACProduct i)).
  Proof.
    iIntros "Hlog (%bs & Hreceipt & Howner & Hdata)".
    iDestruct (ghost_map_lookup with "Hlog Hreceipt") as %Hlookup.
    iExists bs. iFrame "Hlog Howner Hdata". iSplit; first done.
    iIntros "Howner Hdata". iExists bs. by iFrame.
  Qed.
  Lemma ac_log_retire u p i w :
    ac_log w -∗ ac_private u p (ACProduct i) ==∗
    ∃ bs, ⌜ac_saved w !! i = Some bs⌝ ∗ ac_log (ac_retire i w) ∗
      array_owned token u p ∗ copied_array token p bs.
  Proof.
    iIntros "Hlog (%bs & Hreceipt & Howner & Hdata)".
    iDestruct (ghost_map_lookup with "Hlog Hreceipt") as %Hlookup.
    iMod (ghost_map_delete with "Hlog Hreceipt") as "Hlog".
    iModIntro. iExists bs. iFrame "Howner Hdata". by iSplit.
  Qed.
End Products.

Lemma ac_log_empty `{!ghost_mapG Σ nat (list byte)} old pool :
  ⊢ |==> ∃ η, ac_log η (ACWorld old ∅ ∅ pool).
Proof.
  iMod (ghost_map_alloc_empty (K:=nat) (V:=list byte)) as (η) "Hlog".
  iModIntro. by iExists η.
Qed.
