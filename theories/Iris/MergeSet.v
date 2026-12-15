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

Section Constructor.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Local Notation state := (set_world Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation hold := (root γ).
  Implicit Types (w : state) (xs : cache Id) (x src : Id) (q : Qp) (frozen : bool).
  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable view : cache_view Id.
  Variable classes : set_classes Id.
  Variables target memory_error : Id.
  Local Notation own := (graph_handle γ).
  Local Notation installed := (set_runtime γ η κ ζ δ target memory_error).
  Local Notation vacant := (reservation γ η κ ζ classes target δ memory_error).
  Local Notation runtime := (factory_runtime γ η κ ζ classes target δ memory_error).
  Local Notation factory frozen := (make γ η κ ζ classes target δ memory_error frozen).
  Local Notation copy := (transfer_entries γ η κ ζ view).
  Local Notation created w frozen := (allocate classes target w frozen).
  Local Notation result w frozen xs := (copied classes target w frozen xs).

  Definition from_cache frozen : binding Σ Id (option Id).
  Proof.
    refine {| run := λ src Φ, run (factory frozen) None (λ v, match v with
      | None => Φ None
      | Some x => run copy (x,src) (λ _, Φ (Some x))
      end) |}.
    iIntros (src Φ Ψ) "H Hk". iApply (run_wand (factory frozen) with "H").
    iIntros ([x|]) "H"; last by iApply "Hk".
    iApply (run_wand copy with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_from_cache frozen : realizable (from_cache frozen).
  Proof.
    iIntros (src Φ) "H".
    iMod (realize_make γ η κ ζ classes target δ memory_error frozen None _
      with "H") as ([x|]) "H"; last by iExists None.
    iMod (realize_transfer γ η κ ζ view (x,src) _ with "H") as (_) "H".
    by iExists (Some x).
  Qed.

  Variable evidence : Id -> iProp Σ.
  Local Notation argument := (input γ evidence).
  Local Notation source := (reads γ η κ ζ view evidence).

  Lemma readable src w :
    source -∗ runtime w None -∗ argument src (Some src) -∗
    ⌜exists xs, read view w src = Some xs /\ live (SetFactory.heap w) src⌝.
  Proof.
    rewrite factory_storage. iIntros "#Hsource Hw (_ & Hsrc & Hfact)".
    iDestruct "Hw" as (rs) "[Hs _]".
    iDestruct ("Hsource" with "Hs Hfact") as %[xs Hread].
    iDestruct (set_root_live with "Hs Hsrc") as %Hlive. iPureIntro. by exists xs.
  Qed.

  Variable base : collection_model state Id Id.
  Local Notation model := (merge_factory view classes target memory_error base).
  Local Notation output frozen := (owned_binding (@eq (option Id)) own (from_cache frozen)).

  Lemma constructor_spec frozen :
    source -∗ set_new_spec model runtime argument frozen (output frozen).
  Proof.
    iIntros "#Hsource !>" (src obj w) "Harg Hw".
    iDestruct (bi.sep_elim_l with "Harg") as %->.
    iDestruct (readable with "Hsource Hw Harg") as %(xs & Hread & Hlive).
    iDestruct (TupleSet.availability with "Hw") as %Havailable.
    iPoseProof (constructor_correct γ η κ ζ classes target δ memory_error base frozen) as "#Hnew".
    iPoseProof ("Hnew" $! None None w with "[] Hw") as "H"; first done.
    iApply (run_wand (factory frozen) with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (mid Hrun) "[_ Hw]".
    destruct Havailable as [Hgiven|Hused].
    - apply (create_at _ _ _ _ _ _ Hgiven) in Hrun as [-> ->].
      iDestruct (reference_exact γ (Some target) v with "Href") as "[-> Hx]".
      iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _
        (allocated_used classes target w frozen))) in "Hw".
      have Hne : target <> src.
      { intros <-. destruct Hlive as [d Hd]. rewrite /object_at (proj1 Hgiven) in Hd.
        discriminate. }
      have Hafter : read view (created w frozen) src = Some xs.
      { by rewrite /allocate (transfer_stable _ _ _ _ _ _ Hne). }
      iApply (transfer_copy γ η κ ζ view δ classes target memory_error w frozen src xs _
        Hafter with "Hw"). iIntros "Hw". iExists (Returned target).
      iSplitL "Hx"; first by iExists target; iFrame.
      iExists (result w frozen xs). iFrame "Harg".
      iSplit; last by iRight. iPureIntro.
      by apply (merge_at _ _ _ _ _ _ _ _ _ Hread Hgiven).
    - apply (exhausted_at _ _ _ _ _ _ Hused) in Hrun as [-> ->].
      iDestruct "Href" as %Hv. change (v = None) in Hv. subst v. iExists (Raised memory_error).
      iSplit; first done. iExists w. iFrame. iPureIntro.
      by apply (merge_exhausted _ _ _ _ _ _ _ _ _ Hread Hused).
  Qed.
End Constructor.
