From Stdlib Require Import String ZArith.
From iris.program_logic Require Import language adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Examples Named NamedEvaluation
  SlotProgram TruthTest Select FrameExecution MeasuredUpdate.

Local Open Scope string_scope.

(* An effectful length method implemented in the named language.
   The body calls the primitive count, clears the same list and
   returns the saved scalar. The outer runtime dispatches through
   this body both for truth and for ordinary length. *)
Definition draining_body (x : nat) :=
  NamedFrame [("self",x)] []
    (NBindLength "saved" "self" (NCall ClearList "self" (NReturnScalar "saved"))).

Local Notation base := example_model.
Local Notation named_code := (named_machine (Name := string) base).
Local Notation drain w := (clear_payload w 3 receiver_header).

Definition invoke_drain x w out after :=
  ∃ raw k, language.nsteps (Λ := named_code) k ([draining_body x],(w,None)) []
    ([NamedFinished raw],(after,pending_error raw)) ∧ out = convert_scalar 100%Z 5 raw.

Lemma drain_computes w items n :
  payloads (storage w) !! 3 = Some (receiver_header,Published ListPayload items) ->
  inspect_length 100%Z 5 w 3 = Returned n ->
  computes base (draining_body 3) (w,None) 3 (Returned (length_Z n)) (drain w,None).
Proof.
  intros Hrow Hcount. eapply computes_step.
  - eapply NBindLengthStep with (v := 3) (r := Returned n) (after := w);
      [done|by apply size_exact].
  - intros p σ Hstep. inversion Hstep; subst.
    lazymatch goal with
    | Hfetch : fetch _ _ = Some _, Hsize : size_action _ _ _ _ _ |- _ =>
      simpl in Hfetch; injection Hfetch as <-;
      apply size_exact in Hsize as [-> ->]; by rewrite Hcount
    end.
  - eapply computes_call with (x := 3) (after := drain w).
    + done.
    + by exists receiver_header, items.
    + intros r final (hd & ys & Heq & Hr & ->). rewrite Hrow in Heq.
      injection Heq as <- <-. done.
    + eapply computes_step; [apply NScalarStep; done| |apply computes_final].
      intros p σ Hstep. inversion Hstep; subst.
      lazymatch goal with
      | Hfetch : fetch _ _ = Some _ |- _ => simpl in Hfetch; by injection Hfetch as <-
      end.
Qed.

Lemma drain_exact w items z out after :
  payloads (storage w) !! 3 = Some (receiver_header,Published ListPayload items) ->
  length_result (inspect_length 100%Z 5 w 3) = Returned z ->
  (invoke_drain 3 w out after <->
    out = convert_scalar 100%Z 5 (Returned z) ∧ after = drain w).
Proof.
  intros Hrow. destruct (inspect_length 100%Z 5 w 3) as [n|e] eqn:Hcount; last discriminate.
  intros [= <-]. have Hrun := drain_computes w items n Hrow Hcount. split.
  - intros (raw & k & Hsteps & ->).
    destruct (computes_result _ _ _ _ _ _ _ _ _ Hrun Hsteps) as (-> & [= ->]). done.
  - intros [-> ->]. exists (Returned (length_Z n)), 3. by split; first apply Hrun.
Qed.

Definition draining_model : runtime_model (sequence_state nat) nat unit hook :=
  RuntimeModel 100%Z (λ _ x, if Nat.eqb x 3 then Some tt else None)
    (missing_length base) (λ _, invoke_drain) (invoke_callback base)
    (read_payload base) (exception_instance base).
Definition draining_test :=
  ask_truth (λ w x, (None, lookup_length draining_model w x))
    (λ _ _ _ _ _, False) (invoke_length draining_model).

(* Start with the one-element list [self]. The distinct fallback
   operand is never tested. No class changes occur. *)
Definition one_self := append_self (drain (initial_state ListPayload)) 3 receiver_header [].
Definition now_empty := drain one_self.

Theorem length_can_change_its_own_answer :
  selected_run draining_model draining_test [4;3] (short_circuit OrElse tt)
    one_self 3 (Returned 3) now_empty ∧
  payloads (storage now_empty) !! 3 = Some (receiver_header,Published ListPayload []) ∧
  frame_steps draining_model (Running [3] (ReturnLength 0)) (now_empty,None)
    1 (Finished (Returned 0%Z)) (now_empty,None).
Proof.
  split.
  - apply short_circuit_exact. exists (Returned true). split; last done.
    change (truth_call (λ w x, (None,lookup_length draining_model w x))
      (λ _ _ _ _ _, False) (invoke_length draining_model) 3 one_self (Returned true) now_empty).
    apply (count_edge (λ w x, (None,lookup_length draining_model w x))
      (λ _ _ _ _ _,False) (invoke_length draining_model) 3 one_self tt _ _ eq_refl).
    exists (convert_scalar 100%Z 5 (Returned 1%Z)). split; last done.
    apply (drain_exact one_self [3] 1); done.
  - split; first done.
    apply (proj2 (measure_frame draining_model 3 now_empty 1 (Returned 0%Z) now_empty)).
    split; first done.
    exists (convert_scalar 100%Z 5 (Returned 0%Z)). split; last done.
    eapply Dispatch with (s := tt); first done.
    apply (drain_exact now_empty [] 0); done.
Qed.
