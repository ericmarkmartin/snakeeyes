From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage LinearSet SetFactory SetFamily.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization RealizeOwned ObjectCall SetStorage SetState Collections.
From SnakeEyes.Runtime Require Import Length ContainerSize SetCount FactoryCount.
From SnakeEyes.Iris Require Import SetFactory FactoryRun SetCount.

Section Measure.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Variable classes : set_classes Id.
  Variable target : Id.
  Local Notation state := (set_world Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation fact := (set_fact γ ζ target 1).
  Local Notation hold := (root γ).
  Local Notation own := (graph_handle γ).
  Local Notation free w := (SetFactory.fresh target w).
  Local Notation given w := (prepared classes target w).
  Local Notation created w frozen := (allocate classes target w frozen).
  Implicit Types (w : state) (frozen : bool) (err : option Id).

  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable memory_error : Id.
  Local Notation vacant := (reservation γ η κ ζ classes target δ memory_error).
  Local Notation installed := (set_runtime γ η κ ζ δ target memory_error).
  Variable base : collection_model state Id Id.
  Variable maximum : Z.

  Lemma run_fresh_size w frozen :
    (0 <= maximum)%Z ->
    vacant w None ==∗
      ∃ n : length_value maximum, ⌜length_Z n = 0%Z /\ count maximum (created w frozen) target = Some n⌝ ∗
      hold target ∗ installed (created w frozen) None.
  Proof.
    iIntros (Hmax) "Hv".
    iMod (run_fresh γ η κ ζ classes target δ memory_error base w frozen
      with "Hv") as "[Hx Hw]".
    destruct (allocated_count classes target maximum w frozen Hmax) as (n & Hcount & Hn).
    iPoseProof (size_correct γ η κ ζ maximum δ target memory_error) as "#Hsize".
    iPoseProof ("Hsize" $! target target (created w frozen) n with "[//] [Hx] Hw") as "H".
    { by iFrame. }
    iMod (realize_size γ η κ ζ maximum target _ with "H") as (r) "(-> & [_ Hx] & Hw)".
    iModIntro. iExists n. by iFrame.
  Qed.
End Measure.
