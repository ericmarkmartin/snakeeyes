From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage SetFactory LinearSet LinearAdd SetFold TupleSnapshot TupleSet.
From SnakeEyes.Iris Require Import Contract Ownership RootList GraphHandles GraphIndicator
  GraphRoots Realization SequenceStorage DictStorage SetStorage SetState.
From SnakeEyes.Runtime Require Import CheckGraph Tracing Length HashInteger SetFamily HashProbe
  SetRemoval SetCount TupleSetCount.
From SnakeEyes.Iris Require Import Allocation Collection Tracing GraphBootstrap SetFactory
  FactoryExample TupleSnapshot TupleSetRun.

(* The allocation reserve doubles as the first key. It occurs three
   times in the tuple and once in the resulting set. There are enough
   different keys to force a resize while constructing either class. *)
Definition repeated_items : list nat := [4;6;7;4;6;8;9;4].
Definition source_record := initial_record 3 (Objects.TupleItems repeated_items).
Definition source_graph : object_heap nat :=
  <[0 := Some (initial_record 0 (ClassBases []))]>
  (<[1 := Some (initial_record 0 (ClassBases []))]>
  (<[2 := Some (initial_record 0 (ClassBases []))]>
  (<[3 := Some (initial_record 0 (ClassBases []))]>
  (<[4 := Some (initial_record 0 Ordinary)]>
  (<[5 := Some source_record]>
  (<[6 := Some (initial_record 0 Ordinary)]>
  (<[7 := Some (initial_record 0 Ordinary)]>
  (<[8 := Some (initial_record 0 Ordinary)]>
  (<[9 := Some (initial_record 0 Ordinary)]> ∅))))))))).
Definition start : set_world nat :=
  SetWorld (DictionaryWorld (SequenceWorld source_graph ∅) ∅) ∅.
Local Notation classes := example_classes.
Local Notation common := (integer_hash domain64 0).
Local Notation result frozen := (built common 10 classes start frozen repeated_items).

Lemma source_valid : heap_closed source_graph.
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma source_ready : prepared classes 10 start.
Proof.
  split; first done. intros []; apply check_class_exact; vm_compute; reflexivity.
Qed.

Lemma source_read : source_items 3 (SetFactory.heap start) (Some 5) = Some repeated_items.
Proof. apply source_exact. exists source_record. done. Qed.

Lemma source_count frozen : cardinal (result frozen) 10 = 5%Z.
Proof. rewrite tuple_size. done. Qed.

Lemma source_growth frozen : token (table (result frozen) 10) = 1.
Proof. destruct frozen; vm_compute; reflexivity. Qed.

Section Example.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_mapG Σ nat (set_entry nat),
    !ghost_varG Σ (option nat)}.
  Variable base : collection_model (set_world nat) nat nat.
  Local Notation input γ := (tuple_source γ 3 1 (Some 5) (Some 5)).

  Lemma bootstrap_tuple :
    ⊢ |==> ∃ γ η κ ζ δ, reservation γ η κ ζ classes 10 δ 4 start None ∗ input γ ∗ root γ 4.
  Proof.
    iMod (bootstrap_graph _ ∅ source_valid) as (γ) "([Hs Hfacts] & _ & _)".
    { intros y Hy. by rewrite gmultiset_elem_of_empty in Hy. }
    iAssert (object_fact γ 5 1 source_record) with "[Hfacts]" as "Hsource".
    { rewrite /group_facts. iApply (big_sepM_lookup with "Hfacts").
      by rewrite /records lookup_omap. }
    have Hlive : live source_graph 4 by apply check_live_exact.
    iMod (root_acquire _ _ _ 4 Hlive with "Hs") as "[Hs Hreserve]".
    iMod (root_acquire _ _ _ 4 Hlive with "Hs") as "[Hs Hkey]".
    iMod (root_acquire _ _ _ 5 with "Hs") as "[Hs Hx]"; first by exists source_record.
    iMod (new_sequence_store with "Hs") as (η) "Hs".
    iMod (new_dictionary_store with "Hs") as (κ) "Hs".
    iMod (new_set_store with "Hs") as (ζ) "Hs".
    iMod (ghost_var_alloc (None : option nat)) as (δ) "Hslot".
    iModIntro. iExists γ,η,κ,ζ,δ.
    iSplitL "Hs Hslot Hreserve".
    - iSplit; first by iPureIntro; apply source_ready.
      iExists _. rewrite /error_slot. by iFrame.
    - iSplitR "Hkey"; last iExact "Hkey".
      iSplit; first done. iFrame "Hx". iExists source_record,repeated_items. by iFrame.
  Qed.

  Lemma construct_and_keep frozen :
    ⊢ |==> ∃ γ η κ ζ δ w, set_runtime γ η κ ζ δ 10 4 w None ∗
      input γ ∗ root γ 4 ∗ root γ 10 ∗
      ⌜accepted classes common 10 frozen w 10 /\ cardinal w 10 = 5%Z /\
        token (table w 10) = 1 /\ forall y, y ∈ members (table w 10) <-> y ∈ repeated_items⌝.
  Proof.
    iMod bootstrap_tuple as (γ η κ ζ δ) "(Hv & Hsource & Hkey)".
    iMod (keep_result γ η κ ζ common 10 δ classes 4 3 base 1 start frozen _ _ source_read
      with "Hsource Hv") as "(Hsource & Hx & Hw)".
    iModIntro. iExists γ,η,κ,ζ,δ,(result frozen). iFrame "Hw Hsource Hkey Hx". iPureIntro.
    split; first apply built_class. split; first apply source_count.
    split; first apply source_growth. intros y. apply built_member.
  Qed.

  Lemma measure_and_retry (frozen : bool) :
    ⊢ |==> ∃ γ η κ ζ δ w (n : length_value (2^63 - 1)),
      set_runtime γ η κ ζ δ 10 4 w (Some 4) ∗ input γ ∗ root γ 4 ∗
      ⌜length_Z n = 5%Z /\ source_items 3 (SetFactory.heap w) (Some 5) = Some repeated_items⌝.
  Proof.
    iMod bootstrap_tuple as (γ η κ ζ δ) "(Hv & Hsource & Hkey)".
    iMod (measure_result γ η κ ζ common 10 δ classes 4 3 base (2^63 - 1)
      1 start frozen _ _ source_read ltac:(done) with "Hsource Hv") as (n Hn) "[Hsource Hw]".
    iMod (measure_failure γ η κ ζ common 10 δ classes 4 3 base (2^63 - 1)
      1 (result frozen) (negb frozen) (Some 5) with "Hsource Hw") as "[Hsource Hw]".
    iModIntro. iExists γ,η,κ,ζ,δ,(result frozen),n. iFrame "Hw Hsource Hkey". iPureIntro.
    split; first exact Hn.
    exact (source_preserved common classes 10 3 start frozen _ _ _ source_read (proj1 source_ready)).
  Qed.
End Example.
