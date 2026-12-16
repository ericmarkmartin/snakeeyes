From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Objects Truth Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences FrameFacts
  Decision DecisionWP DecisionTyping DecisionObject DecisionCaller FrameTyping ReturnObject ReturnTyping
  ReturnCalls Select SelectType TruthPriority DrainProfile DrainOwnership DrainResults.

(* A pure index on a local lets a contract describe an exact world
   transition. All mutable permissions stay in the runtime. *)
Section Snapshots.
  Context {Σ : gFunctors} {W Id : Type}.
  Definition known_world (x : Id) (w : W) : environment Σ W Id :=
    [(x,λ actual _, ⌜actual = w⌝%I)].

  Definition world_result {A} (w : W) (r : api_result A Id) (after : W)
      (out : api_result A Id) : iProp Σ := ⌜after = w ∧ out = r⌝%I.

  Lemma known_world_evidence (x : Id) (w actual : W) :
    evidence (Σ := Σ) (known_world x w) actual ⊣⊢ ⌜actual = w⌝.
  Proof. by rewrite /known_world /evidence big_sepL_singleton. Qed.
End Snapshots.

Section Typing.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)} {Slot F : Type}.
  Variable m : runtime_model (sequence_state Id) Id Slot F.
  Variable γ : object_names.
  Variable η : gname.
  Variable fault x : Id.
  Variable hd : sequence_header Id.
  Variable w : sequence_state Id.
  Variable items : list Id.
  Hypothesis bound : (0 <= maximum m)%Z.
  Hypothesis profile : reads_then_clears m fault x hd.
  Hypothesis ready : drain_input x hd w items.
  Local Notation ask := (count_question m).
  Local Notation extra := (drain_extra γ η fault x hd).
  Local Notation start xs := (receiver_env xs (known_world x w)).
  Local Notation answer := (tested_count m fault items).
  Local Notation final := (tested_world m fault x hd w items).
  Local Notation tested xs := (λ _ : bool, receiver_env xs (known_world x final)).
  Local Notation path := (λ b, answer = Returned b).
  Local Notation result r := (world_result (Σ := Σ) final r).
  Local Notation empty := (clear_payload w x hd).
  Local Notation observed y := (measured_operand fault x y).

  Lemma type_saved_count_test xs δ Q :
    (∀ e, answer = Raised e -> ⊢ Q final (Raised e)) ->
    operation_typed γ δ objects extra (ask tt) (start xs) x (decision_post (tested xs) path Q).
  Proof.
    intros HQ. eapply typed_by_contract with (P := λ actual, actual = w).
    - exact (saved_truth_contract γ η fault x hd m profile δ).
    - intros actual. rewrite receiver_evidence known_world_evidence. by iIntros "_ $".
    - iIntros (actual out after -> Htest) "_".
      apply (draining_truth m fault x hd profile w items ready) in Htest as [-> ->].
      fold answer. fold final.
      destruct answer as [b|e] eqn:Hr.
      + rewrite /decision_post receiver_evidence known_world_evidence. done.
      + by iApply HQ.
  Qed.

  Lemma type_remeasure δ y b :
    answer = Returned b ->
    typed m γ δ objects extra (known_world y final) (ReturnLength 0) (result (observed y)).
  Proof.
    intros Hyes. eapply TyLength with (x := y); first done.
    eapply typed_by_contract with (P := λ actual, actual = final).
    - exact (saved_size_contract γ η fault x hd m profile δ).
    - intros actual. rewrite known_world_evidence. by iIntros "_ $".
    - iIntros (actual out after -> Hsize) "_". iPureIntro.
      rewrite (test_succeeded m fault x hd w items b Hyes) in Hsize |- *.
      destruct (remeasure m fault x hd w items bound profile ready y _ _ Hsize) as [-> ->].
      done.
  Qed.

  Theorem type_guarded_drain δ :
    decision_typed m ask γ δ objects extra (start []) [] guarded_length
      (result (guarded_scalar answer)).
  Proof.
    eapply TypeDecision with (D := tested []) (P := path) (x := x); [done| |done|].
    - apply type_saved_count_test. intros e He. by rewrite He; iPureIntro.
    - intros [|] Hr; apply TypeLeaf.
      + rewrite Hr. have Hread := type_remeasure δ x true Hr.
        by rewrite /measured_operand decide_True in Hread.
      + apply TyConstant. intros after. rewrite Hr known_world_evidence.
        by iIntros "->".
  Qed.

  Context `{!ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable δ : gname.
  Variable how : connect.
  Variable y : Id.
  Local Notation operand := (picked_operand m fault x items how y).
  Local Notation choice := (short_circuit how tt).

  Theorem type_draining_choice :
    object_decision_typed m ask γ δ objects extra (start [y]) [] choice (result operand).
  Proof.
    eapply short_circuit_typed with (D := tested [y]) (P := path) (x := x) (y := y);
      [done| |done|].
    - intros token. apply type_saved_count_test. intros e He. by rewrite /on_raise /picked_operand He; iPureIntro.
    - intros b Hb after. rewrite receiver_evidence known_world_evidence /picked_operand Hb.
      by iIntros "->".
  Qed.

  (* The selected root is the caller's local. If the test failed,
     the caller is skipped and the indicator carries that error. *)
  Theorem type_choice_then_measure :
    decision_caller_typed m ask γ δ objects extra (start [y]) [] choice (ReturnLength 0)
      (result (picked_measure fault x operand)).
  Proof.
    split; first done. exists (result operand). split; first exact type_draining_choice.
    split.
    - iIntros (after z ε) "Hw [%Heq %Hz]". subst after.
      iExists (known_world z final). rewrite known_world_evidence.
      iFrame "Hw". iSplit; first done. iSplit; last done. iPureIntro.
      rewrite -Hz /picked_measure. rewrite /picked_operand in Hz.
      destruct answer as [b|e] eqn:Hb; last done. by apply (type_remeasure ε z b).
    - iIntros (after e) "[%Heq %He]". iPureIntro. by rewrite -He.
  Qed.
  Corollary draining_caller_wp `{!invGS Σ} :
    list_roots γ [y;x] -∗ machine_token δ ((w,None),None) -∗
    graph_runtime objects γ id extra w None -∗
    decision_wp (return_model m) (result_query ask) δ (enter [y;x] [] choice)
      (caller_transfer m γ δ objects extra (ReturnLength 0)
        (result (picked_measure fault x operand))).
  Proof.
    iIntros "Hroots Ht Hw".
    iApply (decision_caller_wp m ask γ δ objects extra (start [y]) [] choice
      (ReturnLength 0) _ w type_choice_then_measure with "Hroots [] Ht Hw").
    by rewrite receiver_evidence known_world_evidence.
  Qed.
End Typing.
