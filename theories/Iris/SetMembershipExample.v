From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage SetFactory LinearSet LinearAdd SetFold TupleSnapshot TupleSet.
From SnakeEyes.Iris Require Import Contract Ownership RootList GraphHandles GraphIndicator
  GraphRoots Realization SequenceStorage DictStorage SetStorage SetState.
From SnakeEyes.Runtime Require Import HashInteger SetFamily SetCount.
From SnakeEyes.Iris Require Import Allocation SetFactory FactoryExample TupleSnapshot
  TupleSetExample SetMembership.

Section Membership.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_mapG Σ nat (set_entry nat),
    !ghost_varG Σ (option nat)}.
  Variable base : collection_model (set_world nat) nat nat.
  Local Notation classes := example_classes.
  Local Notation common := (integer_hash domain64 0).
  Local Notation input γ := (tuple_source γ 3 1 (Some 5) (Some 5)).
  Local Notation source := (Some 5).
  Local Notation result frozen := (built common 10 classes start frozen repeated_items).
  Local Notation vacant γ η κ ζ δ := (reservation γ η κ ζ classes 10 δ 4 start None).

  (* The probe is the first key, also held as an allocation reserve.
     Retrying while the destination is occupied does not consume it. *)
  Lemma hit_then_exhaustion (frozen : bool) :
    ⊢ |==> ∃ γ η κ ζ δ (first second : api_result bool nat),
      ⌜first = Returned true /\ second = Raised 4⌝ ∗
      set_runtime γ η κ ζ δ 10 4 (result frozen) (pending second) ∗ input γ ∗ root γ 4.
  Proof.
    iMod bootstrap_tuple as (γ η κ ζ δ) "(Hv & Hp & Hq)".
    iMod (lookup_tuple γ η κ ζ δ common classes 10 4 6 3 base 1 source 4 start
      frozen repeated_items source_read with "Hp Hq Hv") as (first ->) "(Hp & Hq & Hw)".
    iMod (skip_lookup γ η κ ζ δ common classes 10 4 6 3 base 1 source 4 (result frozen)
      (negb frozen) with "Hp Hq Hw") as (second ->) "(Hp & Hq & Hw)".
    iModIntro. iExists γ,η,κ,ζ,δ,(Returned true),(Raised 4). by iFrame "Hw Hp Hq".
  Qed.

  Lemma duplicate_source γ η κ ζ δ :
    vacant γ η κ ζ δ ==∗ vacant γ η κ ζ δ ∗ root γ 5.
  Proof.
    iIntros "[%Hgiven H]".
    iDestruct "H" as (rs) "([[[Hseq [Hs Hp]] Hdict] Hsets] & He & Hslot)".
    iMod (root_acquire _ _ _ 5 with "Hs") as "[Hs Hx]"; first by exists source_record.
    iModIntro. iFrame "Hx". iSplit; first done. iExists _.
    rewrite /set_store /dictionary_store /sequence_store. by iFrame.
  Qed.

  (* The source and the search argument have the same identity. The
     two permissions are independent and both survive cleanup. *)
  Lemma alias_miss (frozen : bool) :
    ⊢ |==> ∃ γ η κ ζ δ (out : api_result bool nat), ⌜out = Returned false⌝ ∗
      set_runtime γ η κ ζ δ 10 4 (result frozen) (pending out) ∗ input γ ∗ root γ 5.
  Proof.
    iMod bootstrap_tuple as (γ η κ ζ δ) "(Hv & Hp & _)".
    iMod (duplicate_source with "Hv") as "[Hv Hq]".
    iMod (lookup_tuple γ η κ ζ δ common classes 10 4 6 3 base 1 source 5 start
      frozen repeated_items source_read with "Hp Hq Hv") as (out ->) "(Hp & Hq & Hw)".
    iModIntro. iExists γ,η,κ,ζ,δ,(Returned false). by iFrame "Hw Hp Hq".
  Qed.
End Membership.
