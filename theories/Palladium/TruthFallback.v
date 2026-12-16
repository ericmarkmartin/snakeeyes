From Stdlib Require Import Bool ZArith Lia.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Length Truth.
From SnakeEyes.Iris Require Import Contract Ownership Size Publication Truth.
From SnakeEyes.Palladium Require Import Language Binding Resources Sequences Length Analysis
  DecisionTyping DecisionAnalysis TruthTest TruthSequence TruthPredict AbstractCalls.

Section Fallback.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Implicit Types (w : sequence_state Id) (x : Id).

  Lemma no_boolean w x : bool_lookup ∅ w x = None.
  Proof. rewrite /bool_lookup. destruct (objects w !! x) as [[d|]|]; by rewrite ?lookup_empty. Qed.

  Lemma fallback_failure w x e : fallback limit fault w x = Raised e -> e = fault.
  Proof.
    rewrite /fallback. destruct (effective_slot w x) as [k|] eqn:Hk; last done.
    intros Hr. apply (inspection_failure limit fault w x).
    rewrite /inspect_length Hk. destruct (slot_result _ _ _ _ _); by inversion Hr.
  Qed.

  Lemma fallback_possible w x hd family items info :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (hd,Published family items) ->
    predicts_count items (stored_count info) ->
    slot_evidence w (sequence_class hd) (known_slot info) ->
    match fallback limit fault w x with
    | Returned b => possible (length_prediction limit info) b ∧
        refine_items info b items = items
    | Raised e => when_error (length_prediction limit info) = true ∧ e = fault
    end.
  Proof.
    intros Hvalid Hrow Hcount Hslot.
    have Hmeas := measurement_sound limit fault w x hd family items info Hvalid Hrow Hcount Hslot.
    destruct (sequence_route ∅ w x hd family items Hvalid Hrow) as [_ Hk].
    rewrite /inspect_length in Hmeas. rewrite /fallback.
    destruct (effective_slot w x) as [k|] eqn:Hmethod.
    - destruct (slot_result limit fault k x w) as [n|e] eqn:Hr.
      + split; first by eapply length_possible.
        rewrite /refine_items /learns_empty. unfold slot_evidence in Hslot.
        destruct (known_slot info) as [[|a|]|]; try done.
        have Hstored : k = StoredLength by congruence.
        destruct (Z.eqb (length_Z n) 0) eqn:Hz; last done.
        apply Z.eqb_eq in Hz. subst k. rewrite /slot_result Hrow /checked_length in Hr.
        destruct (decide _) as [Hbound|]; last done. injection Hr as <-.
        change (Z.of_nat (length items) = 0%Z) in Hz. by destruct items.
      + destruct Hmeas as [Hfail ->]. split; last done. by apply length_errors.
    - unfold slot_evidence in Hslot. destruct (known_slot info) as [k|] eqn:Hnone;
        first congruence.
      split.
      + rewrite /possible /chosen /length_prediction Hnone. by eexists.
      + by rewrite /refine_items /learns_empty Hnone.
  Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation query := (question limit fault ∅ tt).

  (* Without boolean methods this contract accepts any live receiver.
     Finding no length slot returns true, whereas an installed but
     failing method leaves its exception pending. *)
  Theorem fallback_contract δ :
    ⊢ generic_truth_spec (truth_slots ∅) (test_method fault) (count_method limit fault)
      (physical δ core) (logical_handle (root γ))
      (truth_entry (truth_slots ∅) (test_method fault) (count_method limit fault) δ).
  Proof.
    iApply implement_truth_entry. iIntros "!>" (x w) "Hx Hw". iSplit.
    - iPureIntro. exists (fallback limit fault w x), w.
      by apply (fallback_selected limit fault ∅ _ _ _ _ (no_boolean w x)).
    - iIntros (out after Hstep).
      apply (fallback_selected limit fault ∅ _ _ _ _ (no_boolean w x))
        in Hstep as [-> ->]. iFrame "Hx".
      destruct (fallback limit fault w x) as [b|e] eqn:Hr; first done.
      have -> := fallback_failure w x e Hr. by iApply raise_fault.
  Qed.

  Variable x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable d : nat.
  Variable items : list Id.
  Variable info : facts.
  Local Notation context ys a := (alias_context γ η x hd d family ys a).
  Local Notation paths := (length_prediction limit info).

  Definition length_env b := context (refine_items info b items) (refine_length info b).

  Lemma fallback_operation δ :
    predicts_count items (stored_count info) ->
    operation_typed γ δ objects aux query (context items info) x
      (decision_post length_env (possible paths) (observed (admits fault (fails paths)))).
  Proof.
    intros Hcount. eapply truth_by_contract with
      (P := λ w, consistent (storage w) ∧
        payloads (storage w) !! x = Some (hd,Published family items)).
    - apply fallback_contract.
    - iIntros (w) "Hw Henv". iEval (rewrite alias_permission) in "Henv".
      iDestruct "Henv" as "[Hpub _]". by iApply (observe_sequence with "Hw Hpub").
    - iIntros (w out after [Hvalid Hrow] Hstep) "Henv".
      apply (fallback_selected limit fault ∅ _ _ _ _ (no_boolean w x)) in Hstep as [-> ->].
      iEval (rewrite alias_permission) in "Henv". iDestruct "Henv" as "[Hpub %Hslot]".
      have Hcase := fallback_possible w x hd family items info Hvalid Hrow Hcount Hslot.
      destruct (fallback limit fault w x) as [b|e]; last done.
      destruct Hcase as [Hpossible Hitems]. rewrite /decision_post /length_env Hitems alias_permission.
      have Hsame : known_slot (refine_length info b) = known_slot info
        by rewrite /refine_length; destruct (learns_empty _ _).
      rewrite Hsame. by iFrame.
  Qed.
End Fallback.
