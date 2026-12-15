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

Section Execute.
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

  Variable evidence : Id -> iProp Σ.
  Variable base : collection_model state Id Id.
  Local Notation argument := (input γ evidence).
  Local Notation source := (reads γ η κ ζ view evidence).
  Local Notation model := (merge_factory view classes target memory_error base).
  Local Notation entry frozen := (from_cache γ η κ ζ δ view classes target memory_error frozen).
  Local Notation real frozen :=
    (realize_from_cache γ η κ ζ δ view classes target memory_error frozen).
  Local Notation create frozen :=
    (constructor_spec γ η κ ζ δ view classes target memory_error evidence base frozen).

  Lemma keep_copy w frozen src xs :
    read view w src = Some xs ->
    source -∗ argument src (Some src) -∗ vacant w None ==∗
    argument src (Some src) ∗ hold target ∗ installed (result w frozen xs) None.
  Proof.
    iIntros (Hread) "#Hsource Harg Hv".
    iDestruct (bi.sep_elim_l with "Hv") as %Hgiven.
    iPoseProof (create frozen with "Hsource") as "#Hnew".
    iPoseProof ("Hnew" $! src (Some src) w with "Harg [Hv]") as "H"; first by iLeft.
    iMod (run_owned (@eq (option Id)) own _ src _ (real frozen) with "H") as (out v) "[Href H]".
    iDestruct "H" as (after Hstep) "[Harg Hw]".
    apply (merge_at _ _ _ _ _ _ _ _ _ Hread Hgiven) in Hstep as [-> ->].
    iDestruct (reference_exact γ (Some target) v with "Href") as "[_ Hx]".
    have Hused := copied_used classes target w frozen xs.
    iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw".
    by iFrame.
  Qed.

  Local Notation release := (λ (_ : Id) (_ : option Id) (before after : state), after = before).
  Variable maximum : Z.
  Local Notation size xs := (Z.of_nat (length xs)).
  Local Notation measured frozen src w Hchecked :=
    (measure_factory γ η κ ζ classes target δ memory_error maximum
      argument (set_call model frozen) (entry frozen) src (Some src) w Hchecked (real frozen)).

  Lemma copy_size w frozen src xs :
    read view w src = Some xs -> (size xs <= maximum)%Z ->
    source -∗ argument src (Some src) -∗ vacant w None ==∗
    ∃ n : length_value maximum, ⌜length_Z n = size xs⌝ ∗
      argument src (Some src) ∗ installed (result w frozen xs) None.
  Proof.
    iIntros (Hread Hbound) "#Hsource Harg Hv".
    iDestruct (bi.sep_elim_l with "Hv") as %Hgiven.
    destruct (measure_copy view classes target memory_error base maximum release
      w frozen src xs (result w frozen xs) Hread Hbound Hgiven ltac:(done))
      as [Hchecked [n [Hn Hexact]]].
    iMod (measured frozen src w Hchecked with "[] Harg [Hv]") as (out after Hstep) "[Hs Hw]".
    - by iApply (create frozen).
    - by iLeft.
    - apply Hexact in Hstep as [-> ->].
      have Hused := copied_used classes target w frozen xs.
      iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw".
      iModIntro. iExists n. by iFrame.
  Qed.

  Lemma retry_copy w frozen src :
    source -∗ argument src (Some src) -∗ installed w None ==∗
    argument src (Some src) ∗ installed w (Some memory_error).
  Proof.
    iIntros "#Hsource Harg Hw".
    iDestruct (installed_used with "Hw") as %Hused.
    iDestruct (readable γ η κ ζ δ view classes target memory_error evidence src w
      with "Hsource [Hw] Harg") as %(xs & Hread & _); first by iRight.
    have Hmake := merge_exhausted view classes target memory_error base w frozen src xs Hread Hused.
    have [Hchecked Hexact] := construction_error (sizes maximum) SetEntries release
      (set_call model frozen (Some src)) w _ _ Hmake.
    iMod (measured frozen src w Hchecked with "[] Harg [Hw]") as (out after Hstep) "[Hs Hw]".
    - by iApply (create frozen).
    - by iRight.
    - apply Hexact in Hstep as [-> ->].
      iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw". by iFrame.
  Qed.
End Execute.
