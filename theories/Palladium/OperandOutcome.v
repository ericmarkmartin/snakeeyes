From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes Interop
  Participants CallExecution NativeExamples NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression FrameSteps Flow FlowRuns
  ParticipantSum MemberRuns DescriptorPlan DescriptorLower DescriptorRuns
  GetterHeap GetterModel GetterProgram GetterPath GetterOutcome StackProgram OperandProgram OperandPath.

(* The source is the ordinary call with two attribute expressions.
   Both occurrences are implemented via the same rooted descriptor
   service. The second occurrence sees the world left by the first. *)
Definition operand_lookup := generic_get (access_attrs operand_calls).
Definition operand_source_api := with_lookup operand_effective operand_lookup.

Theorem sample_source_run pick x use w out t :
  operand_calls 10 [pick;x;use] w out t <->
  flow_execution sample_source operand_source_api no_bits [pick;x;use] w out t.
Proof.
  apply (descriptor_runs access_api no_bits operand_bodies operand_host
    (left_member operand_python access_service) access_model 7 15
    (right_member operand_python access_service) operand_dispatch access_native Sample 3 0);
    done.
Qed.

Lemma operand_service_run x name w r t :
  operand_calls 3 [x;name] w r t <-> operand_lookup x name w r t.
Proof.
  apply (descriptor_entry access_model 7 15 operand_stack
    (nested_member (right_member operand_python access_service)
      (python_member operand_dispatch operand_host access_native)) 3 x name w r t).
  done.
Qed.

Lemma operand_echo d w : effect_at (operand_calls 8 [d]) w (Returned d) w.
Proof.
  intros r t. have H : operand_dispatch 8 [d] w = NativeEntry Echo by done.
  rewrite /operand_calls (call_selected operand_semantics _ _ _ _ H). apply native_echo_run.
Qed.

Lemma operand_reject d w : effect_at (operand_calls 11 [d]) w (Raised 7) w.
Proof.
  intros r t. have H : operand_dispatch 11 [d] w = OtherEntry by done.
  rewrite /operand_calls (call_selected operand_semantics _ _ _ _ H).
  apply (native_external_run operand_dispatch operand_host (reject_call 7)).
Qed.

Lemma operand_getter d x c w : effect_at (operand_calls 4 [d;x;c]) w (access_answer d w) Replaced.
Proof.
  intros r t. eapply iff_trans; first exact (operand_getter_path operand_dispatch access_api
    access_plan access_native d x c w (access_answer 8 w) Replaced eq_refl (access_target_at w) r t).
  destruct w as [[|]|]; [done|apply operand_echo|apply operand_echo].
Qed.

Theorem operand_field w : effect_at (operand_calls 3 [2;6]) w (read_outcome false w) Replaced.
Proof.
  intros r t. rewrite operand_service_run /operand_lookup access_read.
  destruct w; [apply operand_getter|done].
Qed.

Definition sample_result (abort : bool) w := if abort then Raised 7 else read_outcome false w.

Lemma operand_choose x y w : effect_at (operand_calls 22 [x;y]) w (Returned (picked w x y)) w.
Proof.
  exact (pick_path operand_dispatch access_api access_plan access_native x y w (picks_first w) eq_refl).
Qed.

Lemma operand_second (abort : bool) x :
  effect_at (chain (chain (operand_calls 3 [2;6]) (λ v, operand_calls (operand_user abort) [v]))
    (λ y, operand_calls 22 [x;y])) Replaced (if abort then Raised 7 else Returned x) Replaced.
Proof.
  destruct abort.
  - apply chain_error_at. eapply chain_success_at with (value:=13) (mid:=Replaced);
      [apply (operand_field Replaced)|apply operand_reject].
  - eapply chain_success_at with (value:=13) (mid:=Replaced).
    + eapply chain_success_at with (value:=13) (mid:=Replaced);
        [apply (operand_field Replaced)|apply operand_echo].
    + apply (operand_choose x 13 Replaced).
Qed.

Theorem operand_sample abort w :
  effect_at (operand_calls 10 (sample_args abort)) w (sample_result abort w) Replaced.
Proof.
  intros r t. eapply iff_trans; first exact (sample_path operand_dispatch access_api
    access_plan access_native 22 2 (operand_user abort) w eq_refl r t).
  unfold sample_operation. destruct w as [[|]|].
  - destruct abort; exact (chain_error_at _ _ 7 _ _ (operand_field (Installed true)) r t).
  - rewrite (chain_at _ _ 14 _ _ (operand_field (Installed false))). apply operand_second.
  - rewrite (chain_at _ _ 13 _ _ (operand_field Replaced)). apply operand_second.
Qed.

Corollary source_sample abort w :
  effect_at (flow_execution sample_source operand_source_api no_bits (sample_args abort))
    w (sample_result abort w) Replaced.
Proof.
  intros r t. rewrite /sample_args -sample_source_run. apply operand_sample.
Qed.

(* Resolving pick before evaluating its arguments would select the
   second argument and lose the only surviving reference to 14. *)
Theorem early_selection_wrong :
  operand_calls 22 [14;13] (Installed false) (Returned 13) (Installed false) ∧
  operand_calls 10 (sample_args false) (Installed false) (Returned 14) Replaced ∧
  ¬ operand_calls 10 (sample_args false) (Installed false) (Returned 13) Replaced.
Proof.
  rewrite operand_choose !operand_sample. cbn. naive_solver.
Qed.
