From Stdlib Require Import Bool ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Truth.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Resources Sequences Length Analysis AbstractCalls
  DecisionTyping DecisionAnalysis DecisionProof TruthTest TruthSequence TruthPredict TruthFallback
  TruthType SeparateTruth.

Section Typing.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable table : gmap Id length_slot.
  Variable γ : object_names.
  Variable η : gname.
  Variable x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable d : nat.
  Local Notation query := (separate_question limit fault table).
  Local Notation effective := (table !! sequence_class hd).
  Local Notation context items info := (alias_context γ η x hd d family items info).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation results r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation effects D p := (decision_post D (possible p) (results (fails p))).

  Lemma separate_route items info w :
    core w None -∗ evidence (context items info) w -∗
      ⌜separate_slots table w x = (None, inr <$> effective)⌝.
  Proof.
    iIntros "Hw Henv". iEval (rewrite alias_permission) in "Henv".
    iDestruct "Henv" as "[Hpub _]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    destruct (sequence_route ∅ (truth_world table w) x hd family items Hvalid Hrow) as [_ Hslot].
    iPureIntro. by rewrite /separate_slots /truth_slots no_boolean Hslot.
  Qed.

  Definition separate_env k items info b :=
    context (refine_items (probing info k) b items)
      (keep_size info (refine_length (probing info k) b)).

  Lemma separate_length k items info :
    effective = Some k -> predicts_count items (stored_count info) ->
    ∀ token, operation_typed γ token objects aux (query tt) (context items info) x
      (effects (separate_env k items info) (restore_size info (probe_length limit info k))).
  Proof.
    intros Hk Hcount. unfold separate_question, ask_truth.
    set L := effects (separate_env k items info) (restore_size info (probe_length limit info k)).
    eapply truth_by_length with (s := inr k) (K := λ w r, L w (length_truth r)).
    - iIntros (w) "Hw Henv".
      iDestruct (separate_route with "Hw Henv") as %Hr. by rewrite Hr Hk.
    - by iIntros (w r) "$".
    - intros token. apply typed_by_update. iIntros (w) "Hx Hw Henv".
      iEval (rewrite alias_permission) in "Henv". iDestruct "Henv" as "[Hpub %Hsize]".
      iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
      iSplit; first by iPureIntro; exists (slot_result limit fault k x w), w.
      iIntros (out after [-> ->]). iFrame "Hx".
      have Hcase := fallback_possible limit fault (truth_world table w) x hd family items
        (probing info k) Hvalid Hrow Hcount Hk.
      destruct (sequence_route ∅ (truth_world table w) x hd family items Hvalid Hrow) as [_ Hslot].
      change (effective_slot (truth_world table w) x = effective) in Hslot.
      rewrite /fallback Hslot Hk in Hcase.
      change (slot_result limit fault k x (truth_world table w)) with
        (slot_result limit fault k x w) in Hcase.
      destruct (slot_result limit fault k x w) as [n|e].
      + destruct Hcase as [Hpossible Hitems]. iModIntro. iFrame "Hw".
        rewrite /L /decision_post /length_truth /separate_env Hitems alias_permission.
        iSplit; first by iPureIntro; apply restore_possible. by iFrame.
      + destruct Hcase as [Herror ->]. iMod (raise_fault with "Hw") as "Hw". by iFrame.
  Qed.

  Theorem separate_inspector δ :
    inspectors_correct query fault γ δ objects aux
      (separate_prediction limit effective) (describes γ η x hd family d) (S d).
  Proof.
    intros [] i info p Γ Hi (items & Hcount & ->).
    rewrite /separate_prediction. destruct effective as [k|] eqn:Hmethod; intros [= <-].
    - exists x, (separate_env k items info). split; first by apply alias_index.
      split; first by apply separate_length.
      intros b changed Hb. apply restored_length in Hb as ->. split; first apply alias_identities.
      eexists. split; last reflexivity. by apply length_refined.
    - exists x, (λ _, context items info). split; first by apply alias_index. split.
      + unfold separate_question, ask_truth. eapply truth_by_default.
        * iIntros (w) "Hw Henv".
          iDestruct (separate_route with "Hw Henv") as %Hr. by rewrite Hr Hmethod.
        * iIntros (w) "Henv". iFrame. iPureIntro. by eexists.
      + intros [] changed Hchanged; last discriminate. injection Hchanged as <-.
        split; first done. by exists items.
  Qed.
End Typing.
