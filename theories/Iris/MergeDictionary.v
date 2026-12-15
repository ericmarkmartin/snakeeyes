From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictWalk DictStorage HashProbe SetStorage LinearSet SetFactory CachedSet CachedSource MergeSet.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization SequenceStorage DictStorage SetStorage SetState.
From SnakeEyes.Iris Require Import SetExchange CachedSource.
From SnakeEyes.Iris Require Import ObjectCall Collections SetFactory FactoryMeasure CachedSet.
Require SnakeEyes.Iris.TupleSet.
From SnakeEyes.Runtime Require Import Length ContainerSize TemporarySize SetCount MergeCount.
From SnakeEyes.Iris Require Import RealizeOwned MergeSet.
From SnakeEyes.Runtime Require Import CheckGraph HashInteger.
From SnakeEyes.Iris Require Import Allocation GraphBootstrap FactoryExample TupleSetExample MergeCount.

(* A dictionary with a deleted cell, a self-reference as a value and
   two distinct saved hashes. Only the active keys become set edges. *)
Definition graph : object_heap nat :=
  <[10 := Some (initial_record 0 (ClassBases []))]> source_graph.
Definition empty : dictionary_world nat :=
  DictionaryWorld (SequenceWorld graph ∅) ∅.
Definition header := SequenceHeader 10 ∅ [].
Definition insert_cells before cells := put_dictionary before 11 header cells.
Definition allocated := insert_cells empty [].
Definition occupied := insert_cells allocated [Some (4,4)].
Definition deleted := insert_cells occupied [None].
Definition self_ref := insert_cells deleted [None; Some (7,11)].
Definition cells := [None; Some (7,11); Some (8,4)].
Definition source := SetWorld (insert_cells self_ref cells) ∅.
Definition stored_hash (_ key : nat) := Z.of_nat key.
Definition rows : cache nat := [(7,7%Z); (8,8%Z)].
Local Notation classes := example_classes.
Local Notation source_view := (exact_dictionary 10 stored_hash).
Local Notation result frozen := (copied classes 12 source frozen rows).

Lemma graph_valid : heap_closed graph.
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma source_ready : prepared classes 12 source.
Proof. split; first done. intros []; apply check_class_exact; vm_compute; reflexivity. Qed.

Lemma noncolliding : collision_free stored_hash 11 cells.
Proof. by repeat constructor; simpl; set_solver. Qed.

Lemma cached_keys : read source_view source 11 = Some rows.
Proof.
  exact (Runtime.CachedSource.read_dictionary 10 stored_hash source 11 header cells
    ltac:(done) eq_refl noncolliding).
Qed.

Lemma colliding_skipped : read (exact_dictionary 10 (λ _ _, 5%Z)) source 11 = None.
Proof. vm_compute. reflexivity. Qed.

Lemma copy_keys frozen :
  stored_keys (result frozen) 12 = Some [7;8] /\
  stored_cells (mapping (result frozen)) 11 = Some cells /\
  read any_set (result frozen) 12 = Some rows.
Proof.
  split.
  - by rewrite /copied /install updated_keys unpack_values.
  - split; first done. rewrite (Runtime.CachedSource.read_set _ _ _ _ (copied_at _ _ _ _ _)).
    by rewrite unpack_saved.
Qed.

Section Example.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_mapG Σ nat (set_entry nat),
    !ghost_varG Σ (option nat)}.
  Variable base : collection_model (set_world nat) nat nat.
  Local Notation proof γ κ := (dictionary_source γ κ 10 stored_hash 1).
  Local Notation argument γ κ := (CachedSource.input γ (proof γ κ) 11 (Some 11)).

  Lemma bootstrap :
    ⊢ |==> ∃ γ η κ ζ δ, reservation γ η κ ζ classes 12 δ 4 source None ∗
      argument γ κ ∗ root γ 4.
  Proof.
    iMod (bootstrap_graph _ ∅ graph_valid) as (γ) "([Hs _] & _ & _)".
    { intros x Hx. by rewrite gmultiset_elem_of_empty in Hx. }
    iMod (new_sequence_store with "Hs") as (η) "Hs".
    iMod (new_dictionary_store with "Hs") as (κ) "Hs".
    iMod (allocate_dictionary _ _ _ _ _ 11 10 with "Hs") as "(Hs & Hd & Hx & _)";
      [done|apply check_class_exact; vm_compute; reflexivity|].
    iMod (put_dictionary_item Nat.eqb γ η κ allocated _ 11 header [] true 4 4
      with "Hs Hd") as (rs) "(Hs & Hd & _)";
      [apply check_live_exact; done|apply check_live_exact; done|].
    iMod (delete_dictionary_item Nat.eqb γ η κ occupied rs 11 header
      [Some (4,4)] 4 4 4 eq_refl with "Hs Hd") as "(Hs & Hd & Hreserve & Hkey)".
    iMod (put_dictionary_item Nat.eqb γ η κ deleted _ 11 header [None] true 7 11
      with "Hs Hd") as (more) "(Hs & Hd & _)";
      [apply check_live_exact; done|apply check_live_exact; done|].
    iMod (put_dictionary_item Nat.eqb γ η κ self_ref more 11 header
      [None; Some (7,11)] true 8 4 with "Hs Hd") as (last) "(Hs & Hd & _)";
      [apply check_live_exact; done|apply check_live_exact; done|].
    iMod (new_set_store with "Hs") as (ζ) "Hs".
    iMod (ghost_var_alloc (None : option nat)) as (δ) "Hv".
    iModIntro. iExists γ,η,κ,ζ,δ. iSplitL "Hs Hv Hreserve".
    - iSplit; first by iPureIntro; apply source_ready.
      iExists last. rewrite /error_slot. by iFrame.
    - iFrame "Hkey". iSplit; first done. iFrame "Hx".
      iExists header,cells. iFrame. iPureIntro. split; [done|apply noncolliding].
  Qed.

  Lemma copy_dictionary frozen :
    ⊢ |==> ∃ γ η κ ζ δ, set_runtime γ η κ ζ δ 12 4 (result frozen) None ∗
      argument γ κ ∗ root γ 4 ∗ root γ 12 ∗
      ⌜stored_keys (result frozen) 12 = Some [7;8] /\
        stored_cells (mapping (result frozen)) 11 = Some cells⌝.
  Proof.
    iMod bootstrap as (γ η κ ζ δ) "(Hv & Harg & Hkey)".
    iMod (keep_copy γ η κ ζ δ source_view classes 12 4 (proof γ κ) base
      source frozen 11 rows cached_keys with "[] Harg Hv") as "(Harg & Hx & Hw)".
    { iApply read_dictionaries. }
    iModIntro. iExists γ,η,κ,ζ,δ. iFrame. iPureIntro.
    by destruct (copy_keys frozen) as [Hkeys [Hcells _]].
  Qed.
End Example.
