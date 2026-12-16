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
  Local Notation answer := (AppendLength.answer cfg profile γ η δ ζ).
  Local Notation appended := (AppendLength.callback cfg profile m reported γ η δ ζ).
  Local Notation counter := (GraphMeasure.measure cfg γ η δ ζ m ListPayload).
  Local Notation on := (AppendTruth.has_bool enabled).
  Local Notation invoke := (respond cfg profile).
  Local Notation method := (AppendTruth.test cfg profile m reported enabled).
  Local Notation action := (AppendTruth.action cfg profile m reported enabled).
  Local Notation no_singleton := (λ _ : Id, @None bool).

  Definition callback := answer false.
  Definition test (b : bool) := GraphTruth.read cfg m γ η δ ζ sq available no_singleton on
    appended counter (answer b).
  Definition read := test false.

  Lemma realize_callback : realizable callback.
  Proof. apply realize_answer. Qed.

  Lemma realize_test b : realizable (test b).
  Proof.
    exact (GraphTruth.realize_read cfg m γ η δ ζ sq available no_singleton on
      appended counter (answer b) (AppendLength.realize_callback cfg profile m reported γ η δ ζ)
      (realize_measure cfg γ η δ ζ m ListPayload)
      (realize_answer cfg profile γ η δ ζ b)).
  Qed.

  Lemma realize_read : realizable read.
  Proof. apply realize_test. Qed.

  Lemma status_contract (b : bool) :
    ⊢ GraphTruth.predicate_spec cfg γ η δ ζ no_singleton on (invoke b) (answer b).
  Proof.
    iPoseProof (answer_contract cfg profile γ η δ ζ b) as "#Hanswer".
    iIntros "!>" (x w (_ & _ & Henabled)) "Hx Hw".
    apply andb_true_iff in Henabled as [_ Hyes].
    iPoseProof ("Hanswer" $! x x w with "[//] [Hx] Hw") as "H"; first by iFrame.
    iApply (run_effect_wand active (answer b) with "H"). by iIntros (out after _) "[_ Hx]".
  Qed.

  Lemma predicate_contract :
    ⊢ GraphTruth.predicate_spec cfg γ η δ ζ no_singleton on (AppendTruth.predicate cfg profile)
      callback.
  Proof. apply status_contract. Qed.

  Lemma test_contract b : ⊢ unary_spec active loan (method b) (test b).
  Proof.
    iApply (GraphTruth.contract cfg m γ η δ ζ sq available mp no_singleton on (invoke b)
      appended counter (answer b) with "[] [] []").
    - iApply AppendLength.sequence_contract.
    - iApply AppendLength.mapping_contract.
    - iApply status_contract.
  Qed.

  Lemma contract : ⊢ unary_spec active loan action read.
  Proof. apply test_contract. Qed.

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
