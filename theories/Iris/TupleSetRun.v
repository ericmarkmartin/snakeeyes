From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage SetFactory LinearSet LinearAdd SetFold TupleSnapshot TupleSet.
From SnakeEyes.Iris Require Import Contract Ownership RootList GraphHandles GraphIndicator
  GraphRoots Realization SequenceStorage DictStorage SetStorage SetState.
From SnakeEyes.Iris Require Import ObjectCall Collections SetFactory FactoryMeasure
  TupleSnapshot SetFold.

From SnakeEyes.Runtime Require Import Length ContainerSize TemporarySize SetCount TupleSetCount.
From SnakeEyes.Iris Require Import RealizeOwned TupleSet.

Section Execute.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Context {limit : Z}.
  Variable common : hash_value limit.
  Variable target : Id.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Implicit Types (w : state) (xs : list Id) (key : Id).
  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable classes : set_classes Id.
  Variables memory_error tuple_class : Id.
  Local Notation own := (graph_handle γ).
  Local Notation argument := (tuple_source γ tuple_class).
  Local Notation installed := (set_runtime γ η κ ζ δ target memory_error).
  Local Notation vacant := (reservation γ η κ ζ classes target δ memory_error).
  Local Notation source w src := (source_items tuple_class (SetFactory.heap w) src).
  Local Notation result w frozen xs := (built common target classes w frozen xs).
  Implicit Types (src : option Id) (frozen : bool) (q : Qp).
  Variable base : collection_model state Id Id.
  Local Notation model := (tuple_factory common classes target memory_error tuple_class base).
  Local Notation entry frozen :=
    (from_tuple γ η κ ζ common target δ classes memory_error tuple_class frozen).
  Local Notation release := (λ (_ : Id) (_ : option Id) (before after : state), after = before).
  Local Notation src_ref q src := (argument q src src).
  Local Notation real frozen :=
    (realize_from_tuple γ η κ ζ common target δ classes memory_error tuple_class frozen).
  Local Notation create q frozen :=
    (from_tuple_correct γ η κ ζ common target δ classes memory_error tuple_class base q frozen).

  Lemma keep_result q w frozen src xs :
    source w src = Some xs ->
    src_ref q src -∗ vacant w None ==∗
    src_ref q src ∗ hold target ∗ installed (result w frozen xs) None.
  Proof.
    iIntros (Hread) "Hsource Hv".
    iDestruct (bi.sep_elim_l with "Hv") as %Hgiven.
    iPoseProof (create q frozen) as "#Hnew".
    iPoseProof ("Hnew" $! src src w with "Hsource [Hv]") as "H"; first by iLeft.
    iMod (run_owned (@eq (option Id)) own _ src _ (real frozen) with "H") as (out v) "[Href H]".
    iDestruct "H" as (after Hstep) "[Hsource Hw]".
    apply (direct_at _ _ _ _ _ _ _ _ _ _ Hread Hgiven) in Hstep as [-> ->].
    iDestruct (reference_exact γ (Some target) v with "Href") as "[_ Hx]".
    have Hused := proj1 (built_placed common target classes w frozen xs).
    iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw".
    by iFrame.
  Qed.

  Variable maximum : Z.
  Local Notation size xs := (Z.of_nat (length (remove_dups xs))).
  Local Notation run_size q frozen src w Hchecked :=
    (measure_factory γ η κ ζ classes target δ memory_error maximum
      (argument q) (set_call model frozen) (entry frozen) src src w Hchecked (real frozen)).

  Lemma measure_result q w frozen src xs :
    source w src = Some xs -> (Z.of_nat (length xs) <= maximum)%Z ->
    src_ref q src -∗ vacant w None ==∗
    ∃ n : length_value maximum, ⌜length_Z n = size xs⌝ ∗
      src_ref q src ∗ installed (result w frozen xs) None.
  Proof.
    iIntros (Hread Hbound) "Hsource Hv".
    iDestruct (bi.sep_elim_l with "Hv") as %Hgiven.
    destruct (tuple_measure common classes target memory_error tuple_class base maximum release
      w frozen src xs (result w frozen xs) Hread Hbound Hgiven ltac:(done))
      as [Hchecked [n [Hn Hexact]]].
    iMod (run_size q frozen src w Hchecked with "[] Hsource [Hv]") as (out after Hstep) "[Hs Hw]".
    - iApply (create q frozen).
    - by iLeft.
    - apply Hexact in Hstep as [-> ->].
      have Hused := proj1 (built_placed common target classes w frozen xs).
      iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw".
      iModIntro. iExists n. by iFrame.
  Qed.

  Lemma measure_failure q w frozen src :
    src_ref q src -∗ installed w None ==∗
    src_ref q src ∗ installed w (Some memory_error).
  Proof.
    iIntros "Hsource Hw".
    iDestruct (installed_used with "Hw") as %Hused.
    iDestruct (input_readable γ η κ ζ target δ classes memory_error tuple_class q src w
      with "[Hw] Hsource") as %[xs Hread]; first by iRight.
    have Hmake := direct_exhausted common classes target memory_error tuple_class base
      w frozen src xs Hread Hused.
    have [Hchecked Hexact] := construction_error (sizes maximum) SetEntries release
      (set_call model frozen src) w _ _ Hmake.
    iMod (run_size q frozen src w Hchecked with "[] Hsource [Hw]") as (out after Hstep) "[Hs Hw]".
    - iApply (create q frozen).
    - by iRight.
    - apply Hexact in Hstep as [-> ->].
      iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw". by iFrame.
  Qed.
End Execute.
