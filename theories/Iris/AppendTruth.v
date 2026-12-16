From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram Length Truth
  Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphSlot
  GraphList GraphListEdit GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth.
From SnakeEyes.Iris Require Import Contract Effects Ownership Publication Realization RealizeEffects
  Truth GraphList GraphSize StoredTruth GraphTruth GraphMeasure AppendLength.

Section Truth.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable m : Z.
  Variable reported : length_value m.
  Variable enabled : queue_state Id -> Id -> bool.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation hold := (root γ).
  Local Notation loan := (logical_handle hold).
  Local Notation available := SignedScript.available.
  Local Notation sq := (AppendLength.callbacks cfg profile m reported).
  Local Notation mp := (AppendLength.mapping cfg m).
  Local Notation self := (AppendLength.self cfg profile γ η δ ζ).
  Local Notation appended := (AppendLength.callback cfg profile m reported γ η δ ζ).
  Local Notation counter := (GraphMeasure.measure cfg γ η δ ζ m ListPayload).
  Local Notation on := (AppendTruth.has_bool enabled).
  Local Notation test := (AppendTruth.predicate cfg profile).
  Local Notation action := (AppendTruth.action cfg profile m reported enabled).
  Local Notation no_singleton := (λ _ : Id, @None bool).

  Definition callback := chain_binding self (pure_binding (λ _, false)).
  Definition read := GraphTruth.read cfg m γ η δ ζ sq available no_singleton on
    appended counter callback.

  Lemma realize_callback : realizable callback.
  Proof. apply realize_chain; [apply realize_self|apply realize_pure]. Qed.

  Lemma realize_read : realizable read.
  Proof.
    exact (GraphTruth.realize_read cfg m γ η δ ζ sq available no_singleton on
      appended counter callback (AppendLength.realize_callback cfg profile m reported γ η δ ζ)
      (realize_measure cfg γ η δ ζ m ListPayload) realize_callback).
  Qed.

  Lemma predicate_contract :
    ⊢ GraphTruth.predicate_spec cfg γ η δ ζ no_singleton on test callback.
  Proof.
    iPoseProof (self_contract cfg profile γ η δ ζ) as "#Hself".
    iIntros "!>" (x w (_ & _ & Henabled)) "Hx Hw".
    apply andb_true_iff in Henabled as [_ Hyes].
    iPoseProof ("Hself" $! x x w with "[//] [Hx] Hw") as "H"; first by iFrame.
    iApply (run_chain active self _ x (related (AppendLength.append cfg profile x))
      (λ _, succeed false) w (λ _ _, loan x x) with "H []").
    - by iIntros (e last _) "[_ Hx]".
    - iIntros ([] last _) "[_ Hx] Hw". by iApply (run_succeed with "Hw Hx").
  Qed.

  Lemma contract : ⊢ unary_spec active loan action read.
  Proof.
    iApply (GraphTruth.contract cfg m γ η δ ζ sq available mp no_singleton on test
      appended counter callback with "[] [] []").
    - iApply AppendLength.sequence_contract.
    - iApply AppendLength.mapping_contract.
    - iApply predicate_contract.
  Qed.

  Lemma execute x w out last :
    effect_at (action x) w out last ->
    hold x -∗ active w None ==∗ hold x ∗ active last (pending out).
  Proof.
    iIntros (Hdone) "Hx Hw".
    iPoseProof contract as "#Hapi".
    iPoseProof ("Hapi" $! x x w with "[Hx] Hw") as "H"; first by iFrame.
    iMod (realize_read x _ with "H") as (a mid Hrun) "[[_ Hx] Hw]".
    destruct (proj1 (Hdone _ _) Hrun) as [-> ->]. by iFrame.
  Qed.
End Truth.
