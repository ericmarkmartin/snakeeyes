From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution
  NativeExamples.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionCompiler FrameControl FrameSteps ParticipantSum Segment
  Flow FlowControl TailService StackPrefix SegmentPrefix GetterHeap GetterProgram
  OperandProgram OperandOutcome.

Local Open Scope nat_scope.

Definition retained_operands := [ObjectValue 14;ObjectValue 22].
Definition sample_inputs use := body_inputs [22;2;use].
Definition sampled_table := Pools [3] read_names.
Definition sample_pause use :=
  FrameSave sampled_table (sample_inputs use) retained_operands [InvokeObject 2].
Definition evaluated_ops := [ReadLocal 0] ++ field_ops ++ [ReadLocal 2] ++ field_ops.

Section Mixed.
  Context {V A B : Type}.
  Variable choose : nat -> list nat -> V -> destination (operand_frame + unit) callback.
  Variable api : expression_runtime V nat.
  Variable plan : V -> unit -> list nat -> tail_decision nat nat.
  Variable native : participant V nat nat (option callback) A B.
  Local Notation frames := (flow_participant api no_bits operand_bodies).
  Local Notation service := (tail_service plan).
  Local Notation host := (participant_sum frames service).
  Local Notation p := (mixed choose host native).
  Local Notation part := (nested_member (left_member frames service)
    (python_member choose host native)).
  Local Notation seg := (flow_segment api no_bits operand_bodies (operand_code Sample)).
  Local Notation calls := (call (stack_semantics p)).
  Local Notation actual := (replace_calls api calls).
  Variable use : nat.
  Local Notation inputs := (sample_inputs use).
  Local Notation slot := (inl (inl (sample_pause use,operand_code Sample))).
  Local Notation dispatch ks := (Dispatching use [13] (slot::ks)).
  Local Notation start ks := (Dispatching 10 [22;2;use] ks).
  Local Notation push x := (Returned (ObjectValue x)).
  Variables w mid after : V.
  Hypothesis Hfirst : calls 3 [2;6] w (Returned 14) mid.
  Hypothesis Hsecond : calls 3 [2;6] mid (Returned 13) after.

  Lemma operands_ready :
    stack_eval actual sampled_table inputs Possible evaluated_ops [] w
      (λ vs t, vs = request_operands use [13] retained_operands ∧ t = after) (λ _ _,False).
  Proof.
    exists (push 22),w. split; first done.
    exists (push 3),w. split; first done.
    exists (push 2),w. split; first done.
    exists (push 6),w. split; first done.
    exists (push 14),mid. split; first by exists (Returned 14),mid.
    exists (push use),mid. split; first done.
    exists (push 3),mid. split; first done.
    exists (push 2),mid. split; first done.
    exists (push 6),mid. split; first done.
    exists (push 13),after. split; first by exists (Returned 13),after. done.
  Qed.

  (* An actual path up to the inner dispatch. No completed run of
     use is required. The suspended frame stores 14 below its loans. *)
  Theorem reach_operand ks :
    choose 10 [22;2;use] w = PythonFrame (inl Sample) ->
    stack_prefix p (start ks) (w,None) (dispatch ks) (after,None).
  Proof.
    intros Hsel. eapply prefix_step; first apply EnterBody.
    change (select p 10 [22;2;use] w) with (choose 10 [22;2;use] w). rewrite Hsel.
    eapply prefix_then; last exact (prefix_one _ _ _ _ _
      (segment_request api frames seg p part sampled_table inputs ks use [13]
        retained_operands [InvokeObject 2] after)).
    exact (segment_prefix api frames seg p part sampled_table inputs ks
      evaluated_ops [InvokeObject 1;InvokeObject 2] [] w _ _ operands_ready).
  Qed.
End Mixed.

Theorem abstract_pause abort :
  stack_prefix operand_stack (Dispatching 10 (sample_args abort) []) (Installed false,None)
    (Dispatching (operand_user abort) [13]
      [inl (inl (sample_pause (operand_user abort),operand_code Sample))]) (Replaced,None).
Proof.
  eapply (reach_operand operand_dispatch access_api access_plan access_native
    (operand_user abort) _ Replaced); [by apply operand_field|by apply operand_field|done].
Qed.
