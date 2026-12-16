From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import Increment ReferenceCounts FreshStorage ReservePool
  ListRows ListRuntime TupleCollectModel LeafCounts LeafAllocation LeafRegistration.

Local Open Scope Z_scope.

Section Address.
  Context `{Countable Id}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Implicit Types (x old k y : Id) (w : sequence_world Id).

  (* The binding can choose an identity for every non-null result.
     The identity need not be fresh a priori. Retired identities are
     excluded and unused identities carry no unmodeled references. *)
  Definition address_supply w :=
    ∀ p : loc, p.2 ≠ 0 -> ∃ old, ptr old = p ∧ sequence_heap w !! old ≠ Some None ∧
      (sequence_heap w !! old = None -> outside old = 0%nat).

  Lemma insert_before_tuple (effects : sequence_effects Id loc) w x old k y :
    sequence_heap w !! old = None -> old ≠ x ->
    new_tuple_at effects w x -> live (sequence_heap w) y ->
    new_tuple_at effects (add_leaf old k w) x ∧
    live (sequence_heap (add_leaf old k w)) y ∧ old ≠ y.
  Proof.
    intros Hfresh Hne [Hx (d & bases & Hcls & Hkind)] Hy.
    split.
    - split.
      + by rewrite /add_leaf /= /insert_leaf lookup_insert_ne.
      + exists d, bases. split; last done.
        have Hd : old ≠ family_class effects TuplePayload.
        { intros ->. rewrite /object_at Hfresh in Hcls. done. }
        by rewrite /add_leaf /= /insert_leaf /object_at lookup_insert_ne.
    - split; first by apply live_insert.
      intros ->. destruct Hy as [d' Hd]. rewrite /object_at Hfresh in Hd. done.
  Qed.

  Context `{!refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).

  (* One whole low word rules out every live row, including a
     saturated object. The same argument works for a fresh tuple and
     the temporary capsule installed while the tuple is still private. *)
  Lemma fresh_managed w err (p : loc) :
    address_supply w -> p.2 ≠ 0 ->
    runtime w err -∗ low_count p 1 -∗
    ⌜∃ old, ptr old = p ∧ sequence_heap w !! old = None ∧
      outside old = 0%nat⌝.
  Proof.
    iIntros (Haddr Hnz) "Hw Hp".
    destruct (Haddr p Hnz) as (old & <- & Hret & Hout).
    destruct (sequence_heap w !! old) as [[d|]|] eqn:Hold; last first.
    - iPureIntro. exists old. auto.
    - contradiction.
    - iDestruct "Hw" as (roots pool _) "(_ & Hcounts & _)".
      iDestruct (big_sepM_lookup _ _ _ _ Hold with "Hcounts") as "Hlow".
      iDestruct "Hlow" as (n _) "Hlow".
      by iDestruct (count_one_exclusive with "Hp Hlow") as "[]".
  Qed.

  Lemma fresh_leaf w err x (p : loc) :
    address_supply w -> p.2 ≠ 0 ->
    runtime w err -∗ low_count (ptr x) 1 -∗ low_count p 1 -∗
    ⌜∃ old, ptr old = p ∧ sequence_heap w !! old = None ∧
      outside old = 0%nat ∧ old ≠ x⌝.
  Proof.
    iIntros (Haddr Hnz) "Hw Hx Hp".
    iAssert (⌜∃ old, ptr old = p ∧ sequence_heap w !! old = None ∧ outside old = 0%nat⌝)%I
      as %(old & <- & Hfresh & Hout).
    { by iApply (fresh_managed with "Hw Hp"). }
    destruct (decide (old = x)) as [->|Hne].
    { by iDestruct (count_one_exclusive with "Hp Hx") as "[]". }
    iPureIntro. exists old. auto.
  Qed.
End Address.

Lemma location_supply (w : sequence_world loc) outside :
  (∀ x, sequence_heap w !! x ≠ Some None) ->
  (∀ x, sequence_heap w !! x = None -> outside x = 0%nat) ->
  address_supply (λ p, p) outside w.
Proof. intros Hlive Hout p _. exists p. auto. Qed.
