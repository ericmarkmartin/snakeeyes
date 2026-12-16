From iris.algebra Require Import auth gmultiset.
From iris.base_logic.lib Require Import own.
From iris.proofmode Require Import proofmode.

(* Outstanding argument areas are counted by capacity. Two nested
   calls of the same arity receive independent permissions, each of
   which can discharge a single outstanding request of that size. *)
Section Ledger.
  Context `{!inG Σ (authR (gmultisetUR nat))}.

  Definition ledger χ (sizes : gmultiset nat) : iProp Σ := own χ (● sizes).
  Definition lease χ (n : nat) : iProp Σ := own χ (◯ ({[+ n +]} : gmultiset nat)).

  Lemma empty_ledger : ⊢ |==> ∃ χ, ledger χ ∅.
  Proof.
    iMod (own_alloc (● (∅ : gmultiset nat))) as (χ) "H"; first by apply auth_auth_valid.
    by iExists χ.
  Qed.

  Lemma lease_present χ sizes n :
    ledger χ sizes -∗ lease χ n -∗ ⌜n ∈ sizes⌝.
  Proof.
    iIntros "Hn H". iDestruct (own_valid_2 with "Hn H") as %Hv.
    iPureIntro. apply auth_both_valid_discrete in Hv as [Hincl _].
    apply gmultiset_included in Hincl. by multiset_solver.
  Qed.

  Lemma no_lease χ n :
    ledger χ ∅ -∗ lease χ n -∗ False.
  Proof.
    iIntros "Hs Hn". iDestruct (lease_present with "Hs Hn") as %Hn.
    by rewrite gmultiset_elem_of_empty in Hn.
  Qed.

  Lemma issue χ sizes n :
    ledger χ sizes ==∗ ledger χ (sizes ⊎ {[+ n +]}) ∗ lease χ n.
  Proof.
    iIntros "H".
    iMod (own_update _ _ (● (sizes ⊎ {[+ n +]}) ⋅ ◯ ({[+ n +]} : gmultiset nat))
      with "H") as "[$ $]".
    { apply auth_update_alloc, gmultiset_local_update. by rewrite right_id_L. }
    done.
  Qed.

  Lemma surrender χ sizes n :
    ledger χ sizes -∗ lease χ n ==∗ ledger χ (sizes ∖ {[+ n +]}).
  Proof.
    iIntros "Hs Hn". iDestruct (lease_present with "Hs Hn") as %Hn.
    iApply (own_update_2 with "Hs Hn").
    apply auth_update_dealloc, gmultiset_local_update.
    rewrite right_id_L comm_L. by apply gmultiset_disj_union_difference'.
  Qed.
End Ledger.
