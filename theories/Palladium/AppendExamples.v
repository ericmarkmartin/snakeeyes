From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Typing Safety Sequences Length
  Initialization Examples Counterexamples Named Correspondence NamedExamples SharedLength
  ObservedLength Append.
Local Open Scope list_scope.

Definition append_result (out : outcome nat) (σ : machine_state (sequence_state nat) nat) :=
  exit_valid objects out σ ∧
  slot_evidence σ.1 (sequence_class receiver_header) (Some StoredLength) ∧
  ((out = Returned 3%Z ∧
      payloads (storage σ.1) !! 3 = Some (receiver_header, Published ListPayload [4;4;3])) ∨
   (out = Raised 5 ∧
      payloads (storage σ.1) !! 3 = Some (receiver_header, Published ListPayload [4;4]))).

Section Example.
  Variable limit : Z.
  Local Notation model := (sequence_model limit 5).
  Local Notation machine := (named_machine (Name := string) model).
  Local Notation initial := (initial_state ListPayload).
  Local Notation run := (size_trace limit ListPayload TryAppendSelf).
  Local Notation post γ η :=
    (append_reading limit 5 γ η 3 receiver_header receiver_items (Some StoredLength)).

  Theorem try_append_adequacy :
    (3 <= limit)%Z ->
    adequate (Λ := machine) NotStuck (size_program TryAppendSelf) (initial,None) append_result.
  Proof.
    intros Hlimit. eapply lift_lowered; first reflexivity.
    apply (sequence_state_adequacy limit 5 (starting_heap ListPayload) 3 receiver_header
      ListPayload receiver_items exampleΣ (alias_then_length TryAppendSelf) (λ γ η, post γ η)).
    - apply check_closed_exact. vm_compute. reflexivity.
    - done.
    - by apply check_live_exact.
    - intros γ η δ. apply type_try_append.
    - iIntros (γ η w out) "Hw [Hread | [-> [Hpub %Hslot]]]".
      + iDestruct (observe_exit with "Hw Hread") as %Hout.
        destruct Hout as (Hvalid & [_ Hprediction] & Hrow & Hslot).
        iPureIntro. split; first done. split; first done. left. split; last done.
        rewrite Hprediction. by apply checked_value.
      + iDestruct (graph_exit objects exampleΣ γ (sequence_extra 5 γ η) w (Raised 5)
          with "Hw") as %Hvalid.
        iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
        iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
        iPureIntro. split; first done. split; first done. by right.
  Qed.

  Corollary try_append_result out σ :
    (3 <= limit)%Z -> run out σ -> append_result out σ.
  Proof.
    intros Hlimit Hrun. have Hsafe := try_append_adequacy Hlimit.
    exact (adequate_result _ _ _ _ Hsafe [] _ out Hrun).
  Qed.

  (* Both paths are reachable from the very same initial world.
     On failure, the return-length instruction never runs. *)
  Example try_append_success :
    (3 <= limit)%Z -> run (Returned 3%Z) (after_append,None).
  Proof.
    intros Hlimit.
    have Hstep : hook_action 5 TryAppendSelf 3 initial (Returned tt) after_append.
    { exists receiver_header, receiver_items. split; first done. by left. }
    have Htrace := observed_callback_trace limit ListPayload TryAppendSelf after_append Hstep.
    have Hresult : length_result (inspect_length limit 5 after_append 3) = Returned 3%Z.
    { change (length_result (checked_length limit 5 3) = Returned 3%Z). by apply checked_value. }
    by rewrite Hresult in Htrace.
  Qed.

  Example try_append_failure :
    run (Raised 5) (initial,Some 5).
  Proof.
    unfold size_trace. eapply rtc_l.
    { apply named_once. eapply NCopyStep with (v := 3). done. }
    apply rtc_once, named_once.
    eapply NCallStep with (v := 3) (r := Raised 5) (after := initial); first done.
    exists receiver_header, receiver_items. split; first done. by right.
  Qed.
End Example.
