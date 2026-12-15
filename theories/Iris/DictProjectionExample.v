From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed SequenceStorage
  DictWalk DictStorage GraphExtension ContainerAllocation ContainerPlan.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage DictStorage Realization.
From SnakeEyes.Iris Require Import Effects Loan ObjectCall Publication RealizeEffects
  RealizePublication GraphHandles GraphIndicator GraphRoots GraphReplies CountedGraph
  DictionaryState DictionaryCount ContainerAllocation.
From SnakeEyes.Runtime Require Import Collections DictFactory.
From SnakeEyes.Iris Require Import Argument Collections ContainerPlan.
From SnakeEyes.Runtime Require Import PlannedShapes ProjectedList DictProjection.
From SnakeEyes.Iris Require Import CollectionCall DictionaryDispatch.
From SnakeEyes.Runtime Require Import Collection Tracing KeywordExample DictFactoryExample
  DictProjectionExample.
From SnakeEyes.Iris Require Import ProbeStorage DictFactoryExample DictProjection.

Section Snapshots.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_varG Σ (option nat)}.
  Local Notation counted γ η κ δ := (count γ η κ δ 15).
  Local Notation table γ κ xs := (dictionary_fact γ κ 14 1 KeywordExample.header xs).
  Local Notation listed γ η := (published γ η 19 1 (SequenceHeader 6 ∅ []) ListPayload).
  Local Notation paired γ η x := (published γ η x 1 (SequenceHeader 17 ∅ []) TuplePayload).

  Definition snapshot_facts γ η :=
    (listed γ η [20;21] ∗ paired γ η 20 [10;12] ∗ paired γ η 21 [11;14] ∗ root γ 19)%I.

  Lemma get_items :
    ⊢ |==> ∃ γ η κ δ, counted γ η κ δ item_list all_roots None ∗
      table γ κ cells ∗ root γ 14 ∗ snapshot_facts γ η.
  Proof.
    iMod bootstrap as (γ η κ δ) "(Hw & Hd & Hx)".
    iMod (snapshot_tokens γ η κ δ space Items 14 initial initial_roots 1
      KeywordExample.header cells tuples [20;21] item_list (proj1 ready_items) (proj2 ready_items)
      with "Hd Hw") as "(Hd & Htuples & Hlist & Hr & Hw)".
    iModIntro. iExists γ,η,κ,δ. iFrame "Hd Hx". iSplitL "Hw"; first done.
    rewrite /snapshot_facts. iFrame "Hlist Hr".
    by rewrite /shapes /tuples /= right_id.
  Qed.

  Lemma remove_inputs :
    ⊢ |==> ∃ γ η κ δ, counted γ η κ δ detached saved None ∗ table γ κ holes ∗
      snapshot_facts γ η ∗
      ⌜∀ x, x ∈ [10;11;12;14;20;21] -> x ∉ saved /\ x ∈ mark (heap detached) saved⌝.
  Proof.
    iMod get_items as (γ η κ δ) "(Hw & Hd & Hx & Hlist)".
    iEval (rewrite /count storage) in "Hw". iDestruct "Hw" as "[Hs Hrest]".
    iMod (delete_dictionary_item Nat.eqb γ η κ item_list all_roots 14
      KeywordExample.header cells 11 11 14 eq_refl with "Hs Hd") as "(Hs & Hd & Hk & Hv)".
    iMod (drop_extra with "Hs Hv") as "Hs". iMod (drop_extra with "Hs Hk") as "Hs".
    iMod (delete_dictionary_item Nat.eqb γ η κ reduced all_roots 14
      KeywordExample.header remaining 10 10 12 eq_refl with "Hs Hd") as "(Hs & Hd & Hk & Hv)".
    iMod (drop_extra with "Hs Hv") as "Hs". iMod (drop_extra with "Hs Hk") as "Hs".
    iMod (release_dictionary_root with "Hs Hx") as "Hs".
    iModIntro. iExists γ,η,κ,δ. iFrame "Hd Hlist". iSplitL.
    - rewrite /count storage. by iSplitL "Hs".
    - iPureIntro. exact retained.
  Qed.

  Lemma no_list_slot :
    ⊢ |==> ∃ γ η κ δ, counted γ η κ δ initial initial_roots (Some 15) ∗
      table γ κ cells ∗ root γ 14 ∗
      ⌜heap initial !! 20 = None ∧ heap initial !! 21 = None⌝.
  Proof.
    iMod bootstrap as (γ η κ δ) "(Hw & Hd & Hx)".
    iMod (ContainerPlan.exhausted γ η κ δ 15 (request occupied Items) 14 initial
      initial_roots (proj1 (proj2 (proj2 atomic_failure))) with "Hw") as "Hw".
    iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.
End Snapshots.
