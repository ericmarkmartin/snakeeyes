From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop Participants CallExecution NativeExamples.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionExact ExpressionFrame
  FrameSteps Flow FlowCheck FlowBody FlowControl FlowRuns FlowPath ParticipantSum
  TailService FallbackControl FallbackRuns GetterProgram SavedGlobalModel HookStackProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Keep the same Python code paths for the public stack and for any
   native binding that extends the world with private resources. *)
Section Slots.
  Context {V : Type}.
  Variable api : expression_runtime V nat.
  Variable plan : V -> unit -> list nat -> tail_decision nat nat.
  Variable choose : V -> unit -> list nat -> nat * option nat.
  Variable matches : nat -> bool.
  Variable clear : nat -> V -> V -> Prop.
  Local Notation frames := (flow_participant api no_bits access_bodies).
  Local Notation backup := (flow_participant api no_bits backup_body).
  Local Notation plain := (tail_service plan).
  Local Notation pair := (fallback_service choose matches clear).
  Local Notation services := (participant_sum plain pair).
  Local Notation rest := (participant_sum backup services).
  Local Notation host := (participant_sum frames rest).
  Definition caller_slot := left_member frames rest.
  Definition backup_member := nested_member (left_member backup services) (right_member frames rest).
  Definition service_slot := nested_member (right_member backup services) (right_member frames rest).
  Definition plain_slot := nested_member (left_member plain pair) service_slot.
  Definition hook_slot := nested_member (right_member plain pair) service_slot.

  Context {A B : Type}.
  Variable dispatch : nat -> list nat -> V -> destination routed_key callback.
  Variable native : participant V nat nat (option callback) A B.
  Local Notation m := (stack_semantics (mixed dispatch host native)).
  Local Notation calls := (call m).
  Local Notation actual := (replace_calls api calls).

  Lemma run_backup_body old f x name w op u :
    dispatch f [x;name] w = PythonFrame (inr (inl old)) ->
    flow_path actual (Flow.table (backup_body old)) Possible no_bits
      (body_locals (Flow.header (backup_body old)) [x;name]) (Flow.entry (backup_body old)) w op u ->
    ∀ r t, calls f [x;name] w r t <-> op u r t.
  Proof.
    intros Hsel Hpath r t.
    change (dispatch f [x;name] w = PythonFrame (member_label backup_member old)) in Hsel.
    rewrite (call_selected m _ _ _ _ Hsel)
      (executed_flow_member api no_bits backup_body host backup_member dispatch native old).
    eapply path_execution; last exact Hpath.
    exists (backup_code old). have Hcheck := checked_backup old.
    change (object_flow (backup_body old) (length [x;name]) = Some (backup_code old)) in Hcheck.
    rewrite object_flow_iff in Hcheck. exact (proj1 Hcheck).
  Qed.

  Lemma original_hook x name w :
    dispatch 27 [x;name] w = PythonFrame (inr (inl true)) ->
    ∀ r t, calls 27 [x;name] w r t <-> calls 8 [name] w r t.
  Proof.
    intros H. apply (run_backup_body true _ _ _ _ (calls 8 [name]) w H).
    apply finish_path, (invoke_path actual _ _ _ _ _ _ 8 w [name]); first by apply exact_constant.
    eapply exact_cons; [by apply exact_local|apply exact_no_args].
  Qed.

  Lemma replacement_hook x name w :
    dispatch 29 [x;name] w = PythonFrame (inr (inl false)) ->
    ∀ r t, calls 29 [x;name] w r t <-> calls 26 [x;12] w r t.
  Proof.
    intros H. apply (run_backup_body false _ _ _ _ (calls 26 [x;12]) w H).
    apply finish_path, (invoke_path actual _ _ _ _ _ _ 26 w [x;12]); first by apply exact_constant.
    eapply exact_cons; first by apply exact_local.
    eapply exact_cons; [by apply (exact_literal _ _ _ _ _ target_key)|apply exact_no_args].
  Qed.

  Definition plain_through := selected_tail plan (mixed dispatch host native)
    (nested_member plain_slot (python_member dispatch host native)) tt.
  Definition hooks_through := selected_fallback choose matches clear (mixed dispatch host native)
    (nested_member hook_slot (python_member dispatch host native)) tt.
End Slots.
