From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictStorage GraphExtension.
From SnakeEyes.Iris Require Import Contract Realization Ownership SequenceStorage DictStorage.

Section Heap.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Local Notation owns := (object_store γ).
  Local Notation fact x d := (object_fact γ x 1 d).

  (* Allocation establishes all outgoing edges before the record becomes
     observable. Publication of a returned root is a separate operation. *)
  Definition create : binding Σ (Id * object_record Id) unit.
  Proof.
    refine {| run := λ a Φ, (∃ h rs,
      ⌜h !! a.1 = None⌝ ∗ ⌜record_valid (<[a.1 := Some a.2]> h) a.2⌝ ∗
      owns h rs ∗ (owns (<[a.1 := Some a.2]> h) rs -∗ fact a.1 a.2 -∗ Φ tt))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (h rs Hfresh Hd) "[Hs H]".
    iExists h,rs. iFrame. do 2 (iSplit; first done).
    iIntros "Hs Hd". iApply "Hk". by iApply ("H" with "Hs Hd").
  Defined.

  Definition retire : binding Σ Id unit.
  Proof.
    refine {| run := λ x Φ, (∃ h rs d,
      ⌜x ∉ rs⌝ ∗ ⌜no_incoming h x⌝ ∗ owns h rs ∗ fact x d ∗
      (owns (<[x := None]> h) rs -∗ retired γ x -∗ Φ tt))%I |}.
    iIntros (x Φ Ψ) "H Hk". iDestruct "H" as (h rs d Hfree Hiso) "(Hs & Hd & H)".
    iExists h,rs,d. iFrame. do 2 (iSplit; first done).
    iIntros "Hs Hdead". iApply "Hk". by iApply ("H" with "Hs Hdead").
  Defined.

  Lemma realize_create : realizable create.
  Proof.
    iIntros ([x d] Φ) "H". iDestruct "H" as (h rs Hfresh Hd) "[Hs Hk]".
    iMod (object_allocate γ h rs x d Hfresh Hd with "Hs") as "[Hs Hd]".
    iModIntro. iExists tt. by iApply ("Hk" with "Hs Hd").
  Qed.

  Lemma realize_retire : realizable retire.
  Proof.
    iIntros (x Φ) "H". iDestruct "H" as (h rs d Hfree Hiso) "(Hs & Hd & Hk)".
    iMod (object_retire γ h rs x d Hfree Hiso with "Hs Hd") as "[Hs Hdead]".
    iModIntro. iExists tt. by iApply ("Hk" with "Hs Hdead").
  Qed.

  Context `{!ghost_mapG Σ Id (sequence_entry Id), !ghost_mapG Σ Id (dictionary_entry Id)}.
  Variable η κ : gname.
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Local Notation tables := (dictionary_store γ η κ).

  Lemma create_in_store w rs x d (Φ : unit -> iProp Σ) :
    graph w !! x = None -> record_valid (<[x := Some d]> (graph w)) d ->
    tables w rs -∗
    (tables (set_record w x (Some d)) rs -∗ fact x d -∗ ⌜external_record w x⌝ -∗ Φ tt) -∗
    run create (x,d) Φ.
  Proof.
    iIntros (Hfresh Hd) "((%Hseq & Hs & Hp) & Hm & %Hdict) Hk".
    have Hfree := external_fresh _ _ Hseq Hdict Hfresh.
    iExists (graph w),rs. iFrame "Hs". do 2 (iSplit; first done).
    iIntros "Hs Hd". iApply ("Hk" with "[Hs Hp Hm] Hd [//]").
    rewrite /dictionary_store /sequence_store. iFrame. iPureIntro. split.
    - by apply preserve_arrays.
    - by apply preserve_tables.
  Qed.

  Lemma retire_in_store w rs x d (Φ : unit -> iProp Σ) :
    external_record w x -> x ∉ rs -> no_incoming (graph w) x ->
    tables w rs -∗ fact x d -∗
    (tables (set_record w x None) rs -∗ retired γ x -∗ Φ tt) -∗ run retire x Φ.
  Proof.
    iIntros (Hfree Hrs Hiso) "((%Hseq & Hs & Hp) & Hm & %Hdict) Hd Hk".
    iExists (graph w),rs,d. iFrame "Hs Hd". do 2 (iSplit; first done).
    iIntros "Hs Hdead". iApply ("Hk" with "[Hs Hp Hm] Hdead").
    rewrite /dictionary_store /sequence_store. iFrame. iPureIntro. split.
    - by apply preserve_arrays.
    - by apply preserve_tables.
  Qed.
End Heap.
