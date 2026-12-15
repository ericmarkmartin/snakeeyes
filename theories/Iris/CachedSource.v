From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictWalk DictStorage HashProbe SetStorage LinearSet SetFactory CachedSet CachedSource MergeSet.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization SequenceStorage DictStorage SetStorage SetState.

Section Inputs.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Local Notation state := (set_world Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation hold := (root γ).
  Implicit Types (w : state) (xs : cache Id) (x src : Id) (q : Qp) (frozen : bool).

  Definition input (evidence : Id -> iProp Σ) src (obj : option Id) : iProp Σ :=
    (⌜obj = Some src⌝ ∗ hold src ∗ evidence src)%I.
  Definition reads (view : cache_view Id) (evidence : Id -> iProp Σ) : iProp Σ :=
    (□ ∀ src w rs, store w rs -∗ evidence src -∗ ⌜is_Some (read view w src)⌝)%I.

  (* Fractions pin the actual payload read from the common graph.
     Every alias retains its own independent root. *)
  Definition set_source q src : iProp Σ :=
    (∃ h p, set_fact γ ζ src q h p)%I.

  Lemma read_sets q : ⊢ reads any_set (set_source q).
  Proof.
    iIntros "!>" (src w rs) "Hs Hfact". iDestruct "Hfact" as (h p) "Hfact".
    iDestruct (set_lookup with "Hs Hfact") as %Hrow.
    iPureIntro. eexists. exact (Runtime.CachedSource.read_set _ _ _ _ Hrow).
  Qed.

  Variable dict_class : Id.
  Variable saved_in : Id -> Id -> Z.

  Definition dictionary_source q src : iProp Σ :=
    (∃ h cells, ⌜sequence_class h = dict_class /\ collision_free saved_in src cells⌝ ∗
      dictionary_fact γ κ src q h cells)%I.

  Lemma read_dictionaries q :
    ⊢ reads (exact_dictionary dict_class saved_in) (dictionary_source q).
  Proof.
    iIntros "!>" (src w rs) "[Hs _] Hfact".
    iDestruct "Hfact" as (h cells [Hclass Hfree]) "Hfact".
    iDestruct (dictionary_lookup with "Hs Hfact") as %Hrow.
    iPureIntro. eexists. exact (Runtime.CachedSource.read_dictionary _ _ _ _ _ _ Hrow Hclass Hfree).
  Qed.

  Lemma readable_keys view w rs src xs :
    read view w src = Some xs ->
    store w rs -∗ ⌜live (SetFactory.heap w) src /\
      items_live (sequence_part (mapping w)) (fst <$> xs)⌝.
  Proof.
    iIntros (Hread) "(([_ [Hs _]] & _ & %Hd) & _ & %Hsets)".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iPureIntro. exact (transfer_live _ _ _ _ Hsets Hd Hclosed Hread).
  Qed.
End Inputs.
