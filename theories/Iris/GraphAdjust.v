From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Indexed IndexDispatch
  SequenceStorage GraphTuple HintExample GraphCollection GraphCollectionAPI GraphIndex
  GraphSlot GraphSigned.
From SnakeEyes.Iris Require Import Contract Argument Effects Ownership SequenceStorage
  GraphHandles GraphIndicator GraphRoots CountedGraph GraphReplies GraphCollection GraphList
  StorageRead Loan Realization RealizeEffects Methods ItemCalls IndexDispatch
  RealizeIndex GraphMeasure.

Section Signed.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable m : Z.
  Variable base : sequence_model (queue_state Id) Id Id m.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation hold := (root γ).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation model := (GraphSigned.model cfg reserve m base).
  Local Notation kind := (family cfg).
  Local Notation count := (api_result (length_value m) Id).
  Local Notation count_fn := (binding Σ Id count).
  Local Notation size k := (measure cfg γ η δ ζ m k).

  Variable length_fallback : count_fn.

  Definition sizes (k : option array_kind) : count_fn :=
    match k with Some j => size j | None => length_fallback end.

  Definition adjust : count_fn.
  Proof.
    refine {| run := λ x Φ, run (storage_read active (λ w y, Some (kind w y))) x
      (λ k, run (sizes k) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (k) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_adjust : realizable length_fallback -> realizable adjust.
  Proof.
    iIntros (Hcustom x Φ) "H".
    iMod (realize_storage_read _ _ x _ with "H") as ([k|]) "H".
    - by iApply (realize_measure cfg γ η δ ζ m k x).
    - by iApply (Hcustom x).
  Qed.

  Lemma adjust_contract :
    adjust_length_spec base active hold id length_fallback -∗
    adjust_length_spec model active hold id adjust.
  Proof.
    iIntros "#Hcustom !>" (x w Hlen) "Hx Hw".
    iExists w,None,(kind w x). iFrame "Hw". iSplit; first done.
    iIntros "Hw". cbn [id has_seq_length GraphSigned.model] in Hlen.
    rewrite /sizes /id. destruct (kind w x) as [k|] eqn:Hkind.
    - destruct (known cfg w x k Hkind) as (h & xs & Hview).
      have Hrow := proj2 (observed cfg w x k h xs Hview).
      iDestruct "Hw" as (rs) "Hw".
      iPoseProof (run_measure cfg γ η δ ζ m k w rs x xs Hrow with "Hw") as "H".
      iApply (run_wand (size k) with "H"). iIntros (out) "[-> Hw]".
      iExists w. iFrame "Hx". iSplit; last by iExists rs.
      iPureIntro. cbn [seq_length GraphSigned.model]. by rewrite Hview.
    - rewrite -(view_kind cfg w x) in Hkind.
      destruct (view cfg w x) as [[[k h] xs]|] eqn:Hview; first discriminate.
      iPoseProof ("Hcustom" $! x w with "[//] Hx Hw") as "H".
      iApply (run_wand length_fallback with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[Hx Hw]". iExists after. iFrame.
      iPureIntro. cbn [seq_length GraphSigned.model]. by rewrite Hview.
  Qed.

  Lemma adjust_writing :
    adjust_length_spec base active hold id length_fallback -∗
    adjust_length_spec model active (writing hold) fst (reindex_binding adjust fst).
  Proof.
    iIntros "Hbase". iPoseProof (adjust_contract with "Hbase") as "#H".
    iIntros "!>" ([x v] w Hlen) "[Hx Hv] Hw".
    iApply (run_effect_wand active adjust x _ w _ _
      with "(H [//] Hx Hw) [Hv]"). iIntros (out after _) "Hx". by iFrame.
  Qed.
End Signed.
