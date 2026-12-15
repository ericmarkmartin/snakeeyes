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
From SnakeEyes.Runtime Require Import HashInteger LinearRemoval SetFamily SetFold SetAdd
  SetRemoval CheckGraph.
From SnakeEyes.Iris Require Import SetRun FactoryExample TupleSnapshot TupleSetRun
  TupleSetExample MergeCount.

(* Deduplicate a tuple into a mutable set. Delete one key, leaving a
   tombstone. Copy this source into either class and test the old key. *)
Local Notation classes := example_classes.
Local Notation common := (integer_hash domain64 0).
Local Notation first := (built common 10 classes start false repeated_items).
Local Notation holes := (discarded first 10 4).
Definition known_rows : cache nat := [(6,0%Z); (7,0%Z); (8,0%Z); (9,0%Z)].
Local Notation result frozen := (copied classes 11 holes frozen known_rows).

Lemma hole_rows : read any_set holes 10 = Some known_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma hole_count : used (table holes 10) = 4%Z /\ fill (table holes 10) = 5%Z.
Proof. vm_compute. by split. Qed.

Lemma next_ready : prepared classes 11 holes.
Proof.
  split; first by vm_compute.
  intros []; apply check_class_exact; vm_compute; reflexivity.
Qed.

Lemma copy_accepted frozen :
  accepted classes common 11 frozen (result frozen) 11.
Proof.
  apply copied_valid.
  - intros kv. rewrite /known_rows !elem_of_cons elem_of_nil.
    by intros [->|[->|[->|[->|[]]]]].
  - by repeat constructor; simpl; set_solver.
Qed.

Lemma copy_clean frozen :
  fill (table (result frozen) 11) = 4%Z /\
  read any_set (result frozen) 10 = Some known_rows /\
  saved (table (result frozen) 11) = known_rows.
Proof.
  split.
  - rewrite copied_table. have [Hu [Hf _]] := compact_clean known_rows. by rewrite Hf Hu.
  - split; last apply copied_hashes.
    rewrite copied_source; [apply hole_rows|done].
Qed.

Lemma copy_absent frozen :
  bool_decide (4 ∈ members (table (result frozen) 11)) = false.
Proof.
  rewrite -saved_keys copied_hashes. by vm_compute.
Qed.

Section Example.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_mapG Σ nat (set_entry nat),
    !ghost_varG Σ (option nat)}.
  Variable base : collection_model (set_world nat) nat nat.
  Local Notation arg γ ζ := (CachedSource.input γ (set_source γ ζ 1) 10 (Some 10)).
  Local Notation source γ := (tuple_source γ 3 1 (Some 5) (Some 5)).
  Local Notation runtime γ η κ ζ δ := (set_runtime γ η κ ζ δ 11 4).

  Lemma bootstrap_hole :
    ⊢ |==> ∃ γ η κ ζ δ, reservation γ η κ ζ classes 11 δ 4 holes None ∗
      arg γ ζ ∗ source γ ∗ root γ 4.
  Proof.
    iMod bootstrap_tuple as (γ η κ ζ δ) "(Hv & Hsource & Hkey)".
    iMod (keep_result γ η κ ζ common 10 δ classes 4 3 base 1 start false _ _ source_read
      with "Hsource Hv") as "(Hsource & Hx & Hw)".
    have Hgood := proj1 (built_class common 10 classes start false repeated_items).
    iMod (perform_discard γ η κ ζ δ 10 4 common 6 first 10 4 Hgood
      with "Hx Hkey Hw") as (out ->) "(Hx & Hkey & Hw)".
    iEval (rewrite state_storage) in "Hw".
    iDestruct "Hw" as (rs h p) "(Hs & Hfact & He & Herr)".
    iModIntro. iExists γ,η,κ,ζ,δ.
    iSplitL "Hs He Herr".
    - iSplit; first by iPureIntro; apply next_ready. iExists rs. by iFrame.
    - iFrame "Hsource Hkey". iSplit; first done. iFrame "Hx". iExists h,p. by iFrame.
  Qed.

  Lemma copy_then_probe (frozen : bool) :
    ⊢ |==> ∃ γ η κ ζ δ (reply : api_result bool nat), ⌜reply = Returned false⌝ ∗
      runtime γ η κ ζ δ (result frozen) None ∗ arg γ ζ ∗ source γ ∗
      root γ 4 ∗ root γ 11 ∗ ⌜accepted classes common 11 frozen (result frozen) 11⌝.
  Proof.
    iMod bootstrap_hole as (γ η κ ζ δ) "(Hv & Harg & Hsource & Hkey)".
    iMod (keep_copy γ η κ ζ δ any_set classes 11 4 (set_source γ ζ 1) base
      holes frozen 10 known_rows hole_rows with "[] Harg Hv") as "(Harg & Hx & Hw)".
    { iApply read_sets. }
    iMod (perform_contains γ η κ ζ δ 11 4 common 6 (result frozen) 11 4
      (proj1 (copy_accepted frozen)) with "Hx Hkey Hw") as (out ->) "(Hx & Hkey & Hw)".
    rewrite copy_absent.
    iModIntro. iExists γ,η,κ,ζ,δ,(Returned false). iFrame.
    iSplit; first done. iPureIntro. apply copy_accepted.
  Qed.

  Lemma count_then_retry (frozen : bool) :
    ⊢ |==> ∃ γ η κ ζ δ (n : length_value (2^63 - 1)),
      ⌜length_Z n = 4%Z⌝ ∗ runtime γ η κ ζ δ (result frozen) (Some 4) ∗
      arg γ ζ ∗ source γ ∗ root γ 4.
  Proof.
    iMod bootstrap_hole as (γ η κ ζ δ) "(Hv & Harg & Hsource & Hkey)".
    iMod (copy_size γ η κ ζ δ any_set classes 11 4 (set_source γ ζ 1) base (2^63 - 1)
      holes frozen 10 known_rows hole_rows ltac:(done) with "[] Harg Hv") as (n Hn) "[Harg Hw]".
    { iApply read_sets. }
    iMod (retry_copy γ η κ ζ δ any_set classes 11 4 (set_source γ ζ 1) base (2^63 - 1)
      (result frozen) (negb frozen) 10 with "[] Harg Hw") as "[Harg Hw]".
    { iApply read_sets. }
    iModIntro. iExists γ,η,κ,ζ,δ,n. by iFrame.
  Qed.
End Example.
