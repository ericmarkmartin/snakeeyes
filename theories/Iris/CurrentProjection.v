From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Collections SequenceStorage DictWalk DictStorage
  DictFactory ProjectedList DictProjection.
From SnakeEyes.Iris Require Import Contract CollectionCall Collections Ownership SequenceStorage
  DictStorage GraphHandles GraphRoots CountedGraph DictionaryState DictionaryCount
  ContainerPlan DictionaryClear DictProjection ObjectCall RealizeOwned.

Section Framing.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Local Notation state := (dictionary_world Id).
  Local Notation world := (dictionary_runtime γ η κ δ target exc).
  Local Notation raw := (runtime γ η κ δ exc).
  Local Notation self := (receiver γ target).
  Definition current := (∃ h xs, dictionary_fact γ κ target 1 h xs)%I.

  Lemma extract w :
    world w None -∗ raw w None ∗ current.
  Proof.
    rewrite state_storage. iDestruct 1 as (rs h xs) "(Hs & Hd & He & Hv)".
    iSplitR "Hd"; last by iExists h,xs.
    iExists rs. rewrite /count storage /resources. by iFrame.
  Qed.

  Lemma recover w err :
    raw w err -∗ current -∗ world w err.
  Proof.
    iIntros "Hw Hd". iDestruct "Hw" as (rs) "Hw". iDestruct "Hd" as (h xs) "Hd".
    iEval (rewrite /count storage /resources) in "Hw". iDestruct "Hw" as "(Hs & Hv & He)".
    rewrite state_storage. iExists (with_indicator rs err),h,xs. by iFrame.
  Qed.

  (* The table fact can be framed over operations that do not mutate
     the target. It is inside [world] again before reentrant releases. *)
  Lemma frame_collect (m : collection_model state Id Id) op entry :
    collect_spec m raw (graph_handle γ) op entry -∗ collect_spec m world self op entry.
  Proof.
    iIntros "#H !>" (p x w Hvalid) "[%Hx Hp] Hw".
    iDestruct (extract with "Hw") as "[Hw Hd]".
    iPoseProof ("H" $! p x w with "[] Hp Hw") as "Hcall"; first done.
    iApply (run_wand entry with "Hcall"). iIntros (out) "Hpost".
    iDestruct "Hpost" as (last Hstep) "[Hp Hw]". iExists last. iSplit; first done.
    iSplitL "Hp"; first by iFrame. by iApply (recover with "Hw Hd").
  Qed.
End Framing.

Section Installation.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target : Id.
  Variable p : pool Id.
  Variable select : projection -> Id -> list Id.
  Local Notation world := (dictionary_runtime γ η κ δ target (memory_error (factory p))).
  Local Notation self := (receiver γ target).
  Local Notation m := (model p (list_method p select)).

  Lemma realize_mapping_result what x Φ :
    run (effective γ η κ δ p select what) x Φ ==∗
      ∃ out v, result_reference (@eq (option Id)) (graph_handle γ) out v ∗ Φ out.
  Proof.
    iIntros "H".
    iMod (realize_read_dictionary γ η κ (exact (factory p)) x _ with "H") as ([]) "H".
    - by iApply (run_owned _ _ _ x _ (realize_publish γ η κ δ
        (memory_error (factory p)) (request p what)) with "H").
    - by iApply (run_owned _ _ _ x _ (realize_publish γ η κ δ
        (memory_error (factory p)) (method_plan p select what)) with "H").
  Qed.

  Lemma current_mapping what :
    ⊢ collect_spec m world self (Project Mapping what) (effective γ η κ δ p select what).
  Proof.
    iApply (frame_collect γ η κ δ target _ m (Project Mapping what)).
    iApply effective_ok.
  Qed.
End Installation.
