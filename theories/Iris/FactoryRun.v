From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage SetFactory.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization RealizeOwned ObjectCall SetStorage SetState Collections.
From SnakeEyes.Iris Require Import SetFactory.

Section Runs.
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
  Local Notation runtime := (factory_runtime γ η κ ζ classes target δ memory_error).
  Variable base : collection_model state Id Id.
  Local Notation model := (factory classes target memory_error base).

  Lemma run_constructor w frozen :
    runtime w None ==∗
    ∃ out v after, ⌜set_call model frozen None w out after⌝ ∗
      result_reference (@eq (option Id)) own out v ∗ runtime after (pending out).
  Proof.
    iIntros "Hw".
    iPoseProof (constructor_correct γ η κ ζ classes target δ memory_error base frozen) as "#Hnew".
    iPoseProof ("Hnew" $! None None w with "[] Hw") as "H"; first done.
    iMod (run_owned (@eq (option Id)) own _ None _
      (realize_make γ η κ ζ classes target δ memory_error frozen)
      with "H") as (out v) "[Hr H]".
    iDestruct "H" as (after Hstep) "[_ Hw]". iModIntro. iExists out,v,after. by iFrame.
  Qed.

  Lemma run_fresh w frozen :
    vacant w None ==∗ hold target ∗ installed (created w frozen) None.
  Proof.
    iIntros "Hr". iDestruct (bi.sep_elim_l with "Hr") as %Hgiven.
    iMod (run_constructor w frozen with "[Hr]") as (out v after Hrun) "[Href Hw]".
    { by iLeft. }
    apply (create_at _ _ _ _ _ _ Hgiven) in Hrun as [-> ->].
    iDestruct (reference_exact γ (Some target) v with "Href") as "[_ Hx]".
    iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ (allocated_used classes target w frozen))) in "Hw".
    by iFrame.
  Qed.

  Lemma run_exhausted w frozen :
    installed w None ==∗ installed w (Some memory_error).
  Proof.
    iIntros "Hw". iDestruct (installed_used with "Hw") as %Hused.
    iMod (run_constructor w frozen with "[Hw]") as (out v after Hrun) "[_ Hw]".
    { by iRight. }
    apply (exhausted_at _ _ _ _ _ _ Hused) in Hrun as [-> ->].
    by iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw".
  Qed.

  (* The constructor and pop error paths can reserve different
     exception instances without changing either the heap or indicator. *)
  Lemma exchange_reserve w err other :
    installed w err ∗ hold other ⊣⊢
    set_runtime γ η κ ζ δ target other w err ∗ hold memory_error.
  Proof.
    rewrite !state_storage. iSplit;
      iIntros "[H Hr]"; iDestruct "H" as (rs h p) "(Hs & Hx & He & Hslot)";
      iFrame "He"; iExists rs,h,p; by iFrame.
  Qed.
End Runs.
