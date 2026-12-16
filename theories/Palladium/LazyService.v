From Stdlib Require Import String PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionEffects ExpressionExact
  FrameSteps StackProgram Flow FlowControl FlowProgram FlowExact ConditionalTruth
  SavedGlobalModel SavedGlobalProgram LazyModel LazyBinding.

Definition lazy_program take bit :=
  flow_program lazy_dispatch binding_api read_bit (lazy_bodies take bit) 7.
Definition lazy_calls take bit := stack_semantics (lazy_program take bit).
Definition lazy_api take bit := replace_calls binding_api (call (lazy_calls take bit)).

Local Open Scope string_scope.
Local Open Scope nat_scope.

Section Profile.
  Variable take bit : bool.
  Local Notation calls := (call (lazy_calls take bit)).
  Local Notation api := (lazy_api take bit).
  Local Notation native := (callbacks (W:=binding_state) (reject_call 7)).

  Lemma switch_entry w :
    effect_at (calls 3 [2]) w (trigger_reply (canonical_bit bit) w) EchoInstalled.
  Proof.
    apply (switch_frame lazy_dispatch binding_api native take bit); [done|apply trigger_at].
  Qed.

  (* Establish the compiler premise for a real frame on this same
     stack. A malformed receiver is rejected at the outer boundary. *)
  Theorem lazy_installed :
    supplies_truth api (lazy_truth bit) read_bit lazy_outer_table 0.
  Proof.
    apply (supplies_trigger _ _ bit).
    - intros w. exists w,EchoInstalled. split; [apply lazy_truth_at|apply switch_entry].
    - intros x w Hx. split; first by rewrite /lazy_truth (proj2 (Nat.eqb_neq x 2) Hx).
      have Hsel : lazy_dispatch 3 [x] w = OtherEntry by destruct x as [|[|[|x]]]; done.
      intros r t. change (calls 3 [x] w r t <-> r = Raised 7 ∧ t = w).
      rewrite (call_selected (lazy_calls take bit) _ _ _ _ Hsel). apply native_external_run.
  Qed.

  Lemma lazy_echo y w : effect_at (calls 8 [y]) w (Returned y) w.
  Proof.
    intros r u. have H : lazy_dispatch 8 [y] w = NativeEntry Echo by done.
    rewrite (call_selected (lazy_calls take bit) _ _ _ _ H). apply native_echo_run.
  Qed.

  Lemma lazy_picker x y w : effect_at (calls 5 [x;y]) w (Returned y) w.
  Proof.
    by apply (picker_frame lazy_dispatch binding_api native take bit).
  Qed.

  Lemma changed_outer x y w : effect_at (calls 8 [x;y]) w (Raised 7) w.
  Proof.
    intros r u. have H : lazy_dispatch 8 [x;y] w = OtherEntry by done.
    rewrite (call_selected (lazy_calls take bit) _ _ _ _ H). apply native_external_run.
  Qed.
End Profile.
