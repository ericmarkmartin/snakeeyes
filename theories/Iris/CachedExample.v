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
From SnakeEyes.Runtime Require Import Mutation TableLookup CachedLookup.
From SnakeEyes.Iris Require Import Loan Effects HashProbe Mutation TableLookup
  RealizeEffects RealizePublication DictLookupRealization StorageRead.
From SnakeEyes.Runtime Require Import OnError SetRemoval LinearRemoval CachedMembership HashReentry.
From SnakeEyes.Iris Require Import DictionaryState SetExchange ReleaseAll LinearRemoval
  SetRealization FactoryFamily CachedLookup.
From SnakeEyes.Runtime Require Import TemporaryKey SetMembership MergeCount.
From SnakeEyes.Iris Require Import Keyed TemporaryKey MergeSet MergeCount HashReentry.
From SnakeEyes.Runtime Require Import CheckGraph HashInteger.
From SnakeEyes.Iris Require Import FactoryExample MergeDictionary CachedMembership.

(* The cached key is itself the query argument. Give it a distinct
   root in addition to its edges from the dictionary and the copy. *)
Local Notation classes := example_classes.
Local Notation source_view := (exact_dictionary 10 stored_hash).
Local Notation mid frozen := (copied classes 12 source frozen rows).
Local Notation result mutate frozen := (modified classes 12 mutate (mid frozen) 7).
Local Notation hash := (hash_value (2^63-1)).
Definition original (_ : nat) := Some (callback_hash domain64 7).
Definition changed (_ : nat) := Some (callback_hash domain64 17).
Definition failed (_ : nat) := @None hash.

Lemma cases frozen :
  observed false original frozen rows 7 = Returned true /\
  observed false changed frozen rows 7 = Returned false /\
  observed true original frozen rows 7 = Returned frozen /\
  observed true failed frozen rows 7 = Raised 7.
Proof. destruct frozen; repeat split; reflexivity. Qed.

Lemma reentered frozen :
  stored_keys (result true frozen) 12 = Some (if frozen then [7;8] else []) /\
  stored_cells (mapping (result true frozen)) 11 = Some cells.
Proof. destruct frozen; split; reflexivity. Qed.

Section Example.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_mapG Σ nat (set_entry nat),
    !ghost_varG Σ (option nat)}.
  Variable base : collection_model (set_world nat) nat nat.
  Local Notation proof γ κ := (dictionary_source γ κ 10 stored_hash 1).
  Local Notation argument γ κ := (CachedSource.input γ (proof γ κ) 11 (Some 11)).
  Local Notation vacant γ η κ ζ δ := (reservation γ η κ ζ classes 12 δ 4 source None).
  Local Notation installed γ η κ ζ δ := (set_runtime γ η κ ζ δ 12 4).
  Implicit Types (current : nat -> option hash) (mutate frozen : bool).

  Lemma duplicate_key γ η κ ζ δ :
    vacant γ η κ ζ δ ==∗ vacant γ η κ ζ δ ∗ root γ 7.
  Proof.
    iIntros "[%Hgiven H]". iDestruct "H" as (rs) "(Hs & He & Herr)".
    iMod (acquire_root _ _ _ _ _ _ 7 with "Hs") as "[Hs Hkey]".
    { apply check_live_exact. vm_compute. reflexivity. }
    iModIntro. iFrame "Hkey". iSplit; first done. iExists _. by iFrame.
  Qed.

  Lemma check current mutate frozen :
    ⊢ |==> ∃ γ η κ ζ δ out, ⌜out = observed mutate current frozen rows 7⌝ ∗
      installed γ η κ ζ δ (result mutate frozen) (pending out) ∗
      argument γ κ ∗ root γ 7 ∗ root γ 4.
  Proof.
    iMod bootstrap as (γ η κ ζ δ) "(Hv & Hp & Hreserve)".
    iMod (duplicate_key with "Hv") as "[Hv Hq]".
    iMod (lookup_copy γ η κ ζ δ classes 12 4 mutate current source_view 6 (proof γ κ) base
      source frozen 11 rows 7 cached_keys with "[] Hp Hq Hv") as (out ->) "(Hp & Hq & Hw)".
    { iApply read_dictionaries. }
    iModIntro. iExists γ,η,κ,ζ,δ,(observed mutate current frozen rows 7). by iFrame.
  Qed.

  (* While the temporary is dropped, the indicator and the caller
     independently retain the failed query. Clear the indicator, then
     retry with the same arguments and encounter the occupied slot. *)
  Lemma fail_then_retry frozen :
    ⊢ |==> ∃ γ η κ ζ δ (first second : api_result bool nat), ⌜first = Raised 7 /\ second = Raised 4⌝ ∗
      installed γ η κ ζ δ (result true frozen) (pending second) ∗
      argument γ κ ∗ root γ 7 ∗ root γ 4.
  Proof.
    iMod (check failed true frozen) as (γ η κ ζ δ out ->) "(Hw & Hp & Hq & Hreserve)".
    iPoseProof (graph_probe_spec γ δ SetState.heap (SetState.extra γ η κ ζ 12 4)
      (result true frozen) (Some 7) with "Hw") as "H".
    iMod (GraphIndicator.realize_probe δ tt _ with "H") as (observed) "[-> Hw]".
    iPoseProof (graph_clear_spec γ δ SetState.heap (SetState.extra γ η κ ζ 12 4)) as "#Hclear".
    iPoseProof ("Hclear" $! (result true frozen) (Some 7) with "Hw") as "H".
    iMod (GraphIndicator.realize_clear γ δ tt _ with "H") as (_) "H".
    iDestruct "H" as (after Hafter) "Hw".
    change (after = result true frozen) in Hafter. subst after.
    iMod (skip_copy γ η κ ζ δ classes 12 4 true failed source_view 6 (proof γ κ) base
      (result true frozen) (negb frozen) 11 7 with "[] Hp Hq Hw") as (second ->) "(Hp & Hq & Hw)".
    { iApply read_dictionaries. }
    iModIntro. iExists γ,η,κ,ζ,δ,(Raised 7),(Raised 4). by iFrame.
  Qed.
End Example.
