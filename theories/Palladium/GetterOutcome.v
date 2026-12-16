From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes Interop
  Participants CallExecution NativeExamples NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression FrameSteps Flow FlowRuns
  ParticipantSum MemberRuns DescriptorPlan DescriptorLower DescriptorRuns
  GetterHeap GetterModel GetterProgram GetterPath.

Definition read_outcome (again : bool) w : api_result nat nat :=
  match w with
  | Installed true => Raised 7
  | Installed false => Returned (if again then 13 else 14)
  | Replaced => Returned 13
  end.
Definition access_op := generic_get (access_attrs access_calls).
Definition access_read_api := with_lookup access_effective access_op.

Lemma access_source_run key xs w r t :
  key ≠ GetField -> length xs = access_arity key ->
  access_calls (access_function key) xs w r t <->
    flow_execution (access_source key) access_read_api no_bits xs w r t.
Proof.
  intros Hkey Hlen.
  apply (descriptor_runs access_api no_bits access_bodies access_host
    (left_member access_python access_service) access_model 7 15
    (right_member access_python access_service) access_dispatch access_native key 3 0).
  - by destruct key.
  - by destruct key.
  - done.
  - by apply selected_access.
Qed.

Lemma access_service_run x name w r t :
  access_calls 3 [x;name] w r t <-> access_op x name w r t.
Proof.
  apply (descriptor_entry access_model 7 15 access_stack
    (nested_member (right_member access_python access_service)
      (python_member access_dispatch access_host access_native)) 3 x name w r t).
  done.
Qed.

Lemma get_echo d w : effect_at (access_calls 8 [d]) w (Returned d) w.
Proof.
  intros r t. have H : access_dispatch 8 [d] w = NativeEntry Echo by done.
  rewrite /access_calls (call_selected access_semantics _ _ _ _ H). apply native_echo_run.
Qed.

Lemma access_getter_run d x c w :
  effect_at (access_calls 4 [d;x;c]) w (access_answer d w) Replaced.
Proof.
  intros r t. eapply iff_trans; first exact (getter_invoked access_dispatch access_api access_plan access_native
    d x c w (access_answer 8 w) Replaced eq_refl (access_target_at w) r t).
  destruct w as [[|]|]; [done|apply get_echo|apply get_echo].
Qed.

Lemma access_field_at w :
  effect_at (access_calls 3 [2;6]) w (read_outcome false w) Replaced.
Proof.
  intros r t. rewrite access_service_run /access_op access_read.
  destruct w as [[|]|]; [apply access_getter_run|apply access_getter_run|done].
Qed.

Definition reader (again : bool) := if again then 24 else 10.

Theorem access_outcome again w :
  effect_at (access_calls (reader again) [2]) w (read_outcome again w) Replaced.
Proof.
  intros r t. destruct again.
  - eapply iff_trans; first exact (repeated_invoked access_dispatch access_api access_plan
      access_native 2 w eq_refl r t).
    change (chain (access_calls 3 [2;6]) (λ _, access_calls 3 [2;6]) w r t <->
      r = read_outcome true w ∧ t = Replaced).
    destruct w as [[|]|].
    + exact (chain_error_at _ _ 7 _ _ (access_field_at (Installed true)) r t).
    + rewrite (chain_at _ _ 14 _ _ (access_field_at (Installed false))). apply access_field_at.
    + rewrite (chain_at _ _ 13 _ _ (access_field_at Replaced)). apply access_field_at.
  - eapply iff_trans; first exact (read_invoked access_dispatch access_api access_plan
      access_native 2 w eq_refl r t).
    apply access_field_at.
Qed.

Theorem dynamic_reads x name w r t :
  access_calls 22 [x;name] w r t <-> access_op x name w r t.
Proof.
  eapply iff_trans; first exact (variable_invoked access_dispatch access_api access_plan
    access_native x name w eq_refl r t).
  apply access_service_run.
Qed.

Example dynamic_and_literal w r t :
  access_calls 22 [2;6] w r t <-> access_calls 10 [2] w r t.
Proof.
  rewrite dynamic_reads -access_service_run. symmetry.
  exact (read_invoked access_dispatch access_api access_plan
      access_native 2 w eq_refl r t).
Qed.

Example dynamic_errors w :
  effect_at (access_calls 22 [2;12]) w (Raised 15) w ∧
  effect_at (access_calls 22 [2;2]) w (Raised 7) w.
Proof.
  destruct (access_errors access_calls w) as [Hmissing Hbad].
  split; intros r t; rewrite dynamic_reads; [apply Hmissing|apply Hbad].
Qed.
