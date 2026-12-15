From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictWalk DictStorage HashProbe SetStorage LinearSet SetFactory CachedSet CachedSource MergeSet.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization SequenceStorage DictStorage SetStorage SetState.
From SnakeEyes.Iris Require Import SetExchange CachedSource.

Section Transfer.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Local Notation state := (set_world Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation hold := (root γ).
  Implicit Types (w : state) (xs : cache Id) (x src : Id) (q : Qp) (frozen : bool).

  Variable view : cache_view Id.
  Local Notation incoming xs := (fst <$> xs).

  (* Acquire a separate root for every occurrence in the source before
     committing any destination edge. Releasing these roots is part of
     the generic exchange protocol. *)
  Definition snapshot : binding Σ Id (cache Id).
  Proof.
    refine {| run := λ src Φ, (∃ w rs xs,
      ⌜read view w src = Some xs⌝ ∗ store w rs ∗
      (store w (issue rs (incoming xs)) -∗ roots γ (incoming xs) -∗ Φ xs))%I |}.
    iIntros (src Φ Ψ) "H Hk". iDestruct "H" as (w rs xs Hread) "[Hs H]".
    iExists w,rs,xs. iFrame. iSplit; first done.
    iIntros "Hs Hxs". iApply "Hk". by iApply ("H" with "Hs Hxs").
  Defined.

  Lemma realize_snapshot : realizable snapshot.
  Proof.
    iIntros (src Φ) "H". iDestruct "H" as (w rs xs Hread) "[Hs Hk]".
    iDestruct (readable_keys _ _ _ _ _ _ _ _ _ Hread with "Hs") as %[_ Hlive].
    iMod (issue_roots γ η κ ζ w rs _ Hlive with "Hs") as "[Hs Hxs]".
    iModIntro. iExists xs. by iApply ("Hk" with "Hs Hxs").
  Qed.

  Definition put_rows xs (old : set_payload Id) :=
    match values old with
    | [] => Some (incoming xs, unpack xs, ([] : list Id), tt)
    | _ => None
    end.

  Lemma balanced_rows xs : balanced fresh_set (incoming xs) (unpack xs) [].
  Proof. by rewrite /balanced unpack_values /= app_nil_r. Qed.

  Definition transfer_entries : binding Σ (Id * Id) unit.
  Proof.
    refine {| run := λ pair Φ, run snapshot pair.2
      (λ xs, run (edit γ η κ ζ put_rows) (pair.1,xs) Φ) |}.
    iIntros (pair Φ Ψ) "H Hk". iApply (run_wand snapshot with "H").
    iIntros (xs) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_transfer : realizable transfer_entries.
  Proof.
    iIntros ([x src] Φ) "H". iMod (realize_snapshot src _ with "H") as (xs) "H".
    by iApply (realize_edit γ η κ ζ put_rows (x,xs)).
  Qed.

  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable classes : set_classes Id.
  Variable target memory_error : Id.
  Local Notation installed := (set_runtime γ η κ ζ δ target memory_error).
  Local Notation created w frozen := (allocate classes target w frozen).
  Local Notation result w frozen xs := (copied classes target w frozen xs).

  Lemma transfer_copy w frozen src xs (Φ : unit -> iProp Σ) :
    read view (created w frozen) src = Some xs ->
    installed (created w frozen) None -∗
    (installed (result w frozen xs) None -∗ Φ tt) -∗
    run transfer_entries (target,src) Φ.
  Proof.
    intros Hread. rewrite !state_storage.
    iDestruct 1 as (rs h p) "(Hs & Hfact & He & Herr)". iIntros "Hk".
    iDestruct (set_lookup with "Hs Hfact") as %Hset.
    rewrite /allocate updated_set in Hset. injection Hset as <- <-.
    iExists (created w frozen),rs,xs. iFrame "Hs". iSplit; first done.
    iIntros "Hs Hxs".
    iApply (run_edit γ η κ ζ put_rows (created w frozen) (issue rs (incoming xs))
      target (header classes frozen) fresh_set xs (incoming xs) (unpack xs) [] tt Φ eq_refl (balanced_rows xs) with "Hs Hfact Hxs").
    iIntros "Hs Hfact _". iApply "Hk".
    iExists _,(header classes frozen),(unpack xs). by iFrame.
  Qed.
End Transfer.
