From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceCopies.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import Increment ReferenceCounts ReleaseCode Immortal
  CountWord ReleaseCounts RepeatHelpersCode RefcntAdd.

Local Open Scope Z_scope.

(* A sufficient condition for the current 32-bit count representation.
   Either references stay below or at the first immortal word, or the
   logical lower bound already forces the all-ones word. CPython itself
   does not test this predicate. *)
Definition bulk_budget (before extra : nat) :=
  Z.of_nat (before + extra) ≤ immortal_threshold ∨ max_int u32 ≤ Z.of_nat before.

Lemma budget_split before a b :
  bulk_budget before (a+b) -> bulk_budget before a ∧ bulk_budget (before+a) b.
Proof. unfold bulk_budget. lia. Qed.

Lemma bulk_count_matches refs extra n :
  count_matches refs n -> bulk_budget refs extra ->
  count_matches (refs + extra) (bulk_added n (Z.of_nat extra)) ∧
  (immortal n = false -> n + Z.of_nat extra ∈ i64).
Proof.
  rewrite /count_matches /bulk_budget /bulk_added /immortal /immortal_threshold.
  change (max_int u32) with 4294967295.
  intros Hmatch Hbudget. case_bool_decide.
  - split; [lia|discriminate].
  - split; first lia. intros _. change (-2^63 ≤ n + Z.of_nat extra ≤ 2^63-1). lia.
Qed.

Section Budget.
  Context `{Countable Id}.
  Implicit Types (x z : Id) (items : list Id) (k : nat)
    (h : object_heap Id) (roots : gmultiset Id).

  Definition bulk_edges items k : gmultiset Id := list_to_set_disj (copies k items).

  Lemma bulk_edges_count items k z :
    multiplicity z (bulk_edges items k) =
      (k * multiplicity z (list_to_set_disj items))%nat.
  Proof.
    unfold bulk_edges. induction k; first by rewrite /= multiplicity_empty.
    by rewrite /= list_to_set_disj_app multiplicity_disj_union IHk.
  Qed.

  Lemma bulk_edges_cons x items k :
    bulk_edges (x :: items) k = bulk_edges [x] k ⊎ bulk_edges items k.
  Proof.
    apply gmultiset_eq. intros z. rewrite multiplicity_disj_union !bulk_edges_count.
    rewrite !list_to_set_disj_cons !multiplicity_disj_union list_to_set_disj_nil
      multiplicity_empty. nia.
  Qed.

  Lemma bulk_edges_same x k : multiplicity x (bulk_edges [x] k) = k.
  Proof.
    rewrite bulk_edges_count list_to_set_disj_cons multiplicity_disj_union
      multiplicity_singleton_eq list_to_set_disj_nil multiplicity_empty. lia.
  Qed.

  Lemma bulk_edges_other x z k : z ≠ x -> multiplicity z (bulk_edges [x] k) = 0%nat.
  Proof.
    intros Hne. rewrite bulk_edges_count list_to_set_disj_cons multiplicity_disj_union
      multiplicity_singleton_ne; last congruence. rewrite list_to_set_disj_nil multiplicity_empty. lia.
  Qed.

  Variable outside : Id -> nat.

  Definition budgeted_items h roots items k :=
    ∀ z, z ∈ items -> bulk_budget
      (external_count (λ _, outside) h z + multiplicity z roots)
      (multiplicity z (bulk_edges items k)).

  Lemma budgeted_step h roots x items k :
    budgeted_items h roots (x :: items) k ->
    bulk_budget (external_count (λ _, outside) h x + multiplicity x roots) k ∧
    budgeted_items h (roots ⊎ bulk_edges [x] k) items k.
  Proof.
    intros Hbudget. split.
    - specialize (Hbudget x ltac:(apply elem_of_cons; by left)).
      rewrite bulk_edges_cons multiplicity_disj_union bulk_edges_same in Hbudget.
      by apply (proj1 (budget_split _ _ _ Hbudget)).
    - intros z Hz. specialize (Hbudget z ltac:(apply elem_of_cons; by right)).
      rewrite bulk_edges_cons multiplicity_disj_union in Hbudget.
      rewrite multiplicity_disj_union Nat.add_assoc.
      by apply (proj2 (budget_split _ _ _ Hbudget)).
  Qed.
End Budget.

Section Count.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  Lemma wp_bulk_add api check (h : object_heap Id) roots x v k :
    live h x -> val_to_Z v i64 = Some (Z.of_nat k) ->
    bulk_budget (external_count (λ _, outside) h x + multiplicity x roots) k ->
    fntbl_entry api (impl__Py_RefcntAdd check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    counts h roots -∗ upper_words ptr h -∗
    WP call_index api (ptr x) v
      {{ _, counts h (roots ⊎ bulk_edges [x] k) ∗ upper_words ptr h }}.
  Proof.
    iIntros ([d Hx] Hv Hbudget) "Hapi Hcheck Hcounts Hupper".
    rewrite /physical_counts /upper_words.
    iEval (rewrite /physical_counts (big_sepM_delete _ h x (Some d) Hx)) in "Hcounts".
    iEval (rewrite /upper_words (big_sepM_delete _ h x (Some d) Hx)) in "Hupper".
    iDestruct "Hcounts" as "[Hlo Hothers]". iDestruct "Hupper" as "[Hhi Hrest]".
    iDestruct "Hlo" as (n Hmatch) "Hlo".
    iDestruct (join_count with "Hlo Hhi") as (q Hq) "(Hword & Hclose)".
    destruct (bulk_count_matches _ _ _ Hmatch Hbudget) as [Hafter Hsum].
    have Hsafe : immortal n = false -> q = 1%Qp ∧ n + Z.of_nat k ∈ i64.
    { intros Hm. split; last by apply Hsum.
      destruct Hq as [->|Hq]; [discriminate|done]. }
    have Hn : n ∈ u32.
    { destruct Hmatch as [[? ?] _]. change (0 ≤ n ≤ max_int u32). lia. }
    iPoseProof (wp_refcnt_add_bit api check (ptr x) v n _ q Hv Hn Hsafe
      with "Hapi Hcheck Hword") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[_ Hword]".
    iDestruct ("Hclose" with "[] [] Hword") as "[Hlo Hhi]".
    { iPureIntro. destruct Hafter as [[? ?] _].
      change (0 ≤ bulk_added n (Z.of_nat k) ≤ max_int u32). lia. }
    { by iPureIntro; intros ->. }
    rewrite (big_sepM_delete _ h x (Some d) Hx)
      (big_sepM_delete (upper_cell ptr) h x (Some d) Hx).
    iFrame "Hhi Hrest". iSplitL "Hlo".
    - iExists (bulk_added n (Z.of_nat k)). iFrame. iPureIntro.
      by rewrite multiplicity_disj_union bulk_edges_same Nat.add_assoc.
    - iApply (big_sepM_mono with "Hothers"). intros z entry Hz.
      apply lookup_delete_Some in Hz as [Hne _].
      rewrite /count_cell multiplicity_disj_union bulk_edges_other; last congruence.
      by rewrite Nat.add_0_r.
  Qed.
End Count.
