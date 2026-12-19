From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.CPython Require Import Increment CountWord ReferenceCounts ReleaseCounts SharedCount.

Local Open Scope Z_scope.

(* The general count invariant admits objects that became immortal
   earlier. A client expecting a destructor on the last drop needs a
   stronger witness for the actual count at that point. *)
Section Ledger.
  Context `{Countable Id}.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (x y : Id)
    (entry : option (object_record Id)) (d : object_record Id).

  Definition represented_refs h rs x :=
    (external_count (λ _, outside) h x + multiplicity x rs)%nat.
  Definition exact_value h rs x :=
    if fixed x then max_int u32 else Z.of_nat (represented_refs h rs x).

  Lemma exact_extra h rs x :
    fixed x = false ->
    exact_value h (rs ⊎ {[+ x +]}) x = exact_value h rs x + 1.
  Proof.
    intros Hx. rewrite /exact_value /represented_refs Hx multiplicity_disj_union
      multiplicity_singleton_eq. lia.
  Qed.

  Lemma exact_other h rs x y :
    y ≠ x -> exact_value h (rs ⊎ {[+ x +]}) y = exact_value h rs y.
  Proof.
    intros Hne. rewrite /exact_value /represented_refs multiplicity_disj_union
      multiplicity_singleton_ne; last congruence. by rewrite Nat.add_0_r.
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.

  Definition exact_cell h rs x entry :=
    if entry is Some _ then count_words (ptr x) (exact_value h rs x) else emp%I.
  Definition exact_counts h rs :=
    ([∗ map] x ↦ v ∈ h, exact_cell h rs x v)%I.
  Definition exact_others h rs x :=
    ([∗ map] y ↦ v ∈ delete x h, exact_cell h rs y v)%I.

  Lemma exact_split h rs x d :
    object_at h x d -> exact_counts h rs ⊣⊢
      count_words (ptr x) (exact_value h rs x) ∗ exact_others h rs x.
  Proof. intros Hx. by rewrite /exact_counts (big_sepM_delete _ _ _ _ Hx). Qed.

  Lemma exact_others_pin h rs x :
    exact_others h (rs ⊎ {[+ x +]}) x ⊣⊢ exact_others h rs x.
  Proof.
    have Hcell : ∀ y v, delete x h !! y = Some v ->
      exact_cell h (rs ⊎ {[+ x +]}) y v = exact_cell h rs y v.
    { intros y [d|] Hy; last done. rewrite /exact_cell exact_other; first done.
      intros ->. by rewrite lookup_delete_eq in Hy. }
    by iSplit; iIntros "H"; iApply (big_sepM_mono with "H"); intros y v Hy; rewrite (Hcell _ _ Hy).
  Qed.

  (* Expose the same memory to ordinary count clients. At fixed
     objects the saturated count is read-only and shared. *)
  Lemma exact_weaken h rs :
    (∀ x, live h x -> fixed x = false -> (0 < represented_refs h rs x)%nat) ->
    exact_counts h rs -∗ physical_counts ptr (λ _, outside) h rs ∗ upper_words ptr h.
  Proof.
    iIntros (Hpos) "H". rewrite /physical_counts /upper_words -big_sepM_sep.
    iApply (big_sepM_mono with "H"). intros x [d|] Hd; last by iIntros "_".
    iIntros "[Hlo $]". iExists (exact_value h rs x).
    iAssert (⌜exact_value h rs x ≤ max_int u32⌝)%I as %Hmax.
    { iDestruct "Hlo" as "(_ & _ & %v & %q & %Hv & _)".
      by iPureIntro; exact (proj2 (val_to_Z_in_range _ _ _ (proj1 Hv))). }
    iFrame "Hlo". iPureIntro. rewrite /exact_value in Hmax |- *.
    destruct (fixed x) eqn:Hfixed; first by apply saturation_sticky.
    have Hlower := Hpos x (ex_intro _ d Hd) Hfixed.
    split; last by left. lia.
  Qed.
End Ledger.
