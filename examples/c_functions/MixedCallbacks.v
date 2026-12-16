From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup HookOverride RetainedHook
  Interop NativeExamples CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame ExpressionHook
  ExpressionRelayHook FrameControl FrameCaller FrameSteps FrameStackRuns StackProgram StackRuns
  StackCallbacks ExpressionProduct FrameProduct.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution.

Local Open Scope nat_scope.

(* The additional component records which object was retained by an
   explicit Py_IncRef import. The Python attribute example itself
   changes the hook world, leaving this record and C storage alone. *)
Definition observed := (hook_world * list nat)%type.
Definition record_retain (x : nat) (w : observed) : observed := (w.1,x :: w.2).
Definition choose_entry (f : nat) xs (w : observed * state) := callback_route f xs w.1.1.
Definition callback_interface model :=
  extend_expression state (extend_expression (list nat) (field_api model)).
Definition c_callbacks ptr syms := methods ptr syms record_retain (reject_call 7).
Definition mixed_program ptr syms model :=
  mixed choose_entry (frame_participant (callback_interface model) callback_bodies)
    (c_callbacks ptr syms).

Section Execution.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable model : lookup_model hook_world nat unit.
  Local Notation api := (callback_interface model).
  Local Notation python := (frame_participant api callback_bodies).
  Local Notation native := (c_callbacks ptr syms).
  Local Notation p := (mixed_program ptr syms model).
  Local Notation m := (stack_semantics p).
  Local Notation machine := (replace_calls api (call m)).
  Local Notation frame k x := (frame_change (method_body syms k) NULL_loc (address_of ptr x)).

  Lemma mixed_caller f fn x w out after :
    enter m (PythonFrame CallerFrame) f [fn;x] w out after <->
    call m fn [x] w out after.
  Proof.
    rewrite (executed_python choose_entry api callback_bodies native CallerFrame).
    exact (caller_body_execution machine 14 fn x w out after).
  Qed.

  Lemma mixed_reader f prev σ out u τ :
    enter m (PythonFrame ReaderFrame) f [] ((hook_start,prev),σ) out (u,τ) <->
    extend_effect (frame_execution read_body (field_api model) []) (hook_start,prev) out u ∧ τ = σ.
  Proof.
    destruct u as [v next].
    rewrite (executed_python choose_entry api callback_bodies native ReaderFrame).
    rewrite (frame_product read_body (extend_expression (list nat) (field_api model))
      (call m) [] _ compile_read); last by repeat constructor.
    have Hread := frame_product read_body (field_api model)
      (call_object (extend_expression (list nat) (field_api model))) [] _ compile_read
      ltac:(by repeat constructor).
    by rewrite (Hread _ _ _ _ _).
  Qed.

  Theorem mixed_echo w prev σ x out u next τ :
    linked syms σ ->
    stack_terminates p (Dispatching 13 [15;x] []) (((w,prev),σ),None)
      out ((u,next),τ) <->
      out = Returned x ∧ u = w ∧ next = x :: prev ∧ frame Echo x σ τ.
  Proof.
    intros H. rewrite call_termination.
    transitivity (call m 15 [x] ((w,prev),σ) out ((u,next),τ)).
    { exact (mixed_caller 13 15 x _ _ _). }
    transitivity (out = Returned x ∧ (u,next) = (w,x :: prev) ∧ frame Echo x σ τ).
    { exact (execute_echo choose_entry python ptr syms record_retain (reject_call 7)
        15 x (w,prev) σ out (u,next) τ H). }
    naive_solver.
  Qed.

  Theorem mixed_relay prev σ out u next τ :
    linked syms σ ->
    stack_terminates p (Dispatching 13 [10;11] []) (((hook_start,prev),σ),None)
      out ((u,next),τ) <->
      frame_execution read_body (field_api model) [] hook_start out u ∧
      next = prev ∧ frame Relay 11 σ τ.
  Proof.
    intros H. rewrite call_termination.
    transitivity (call m 10 [11] ((hook_start,prev),σ) out ((u,next),τ)).
    { exact (mixed_caller 13 10 11 _ _ _). }
    transitivity ((frame_execution read_body (field_api model) [] hook_start out u ∧
      next = prev) ∧ frame Relay 11 σ τ); last tauto.
    apply (relay_preserving choose_entry python ptr syms record_retain (reject_call 7)
      10 11 (hook_start,prev) σ out (u,next) τ
      (extend_effect (frame_execution read_body (field_api model) [])) H).
    intros s r v t. exact (mixed_reader 11 prev s r v t).
  Qed.

  Theorem mixed_relay_exit prev σ expected final :
    linked syms σ ->
    effect_at (get model Attribute 2 6) hook_start expected final ->
    ∀ out u next τ,
    stack_terminates p (Dispatching 13 [10;11] []) (((hook_start,prev),σ),None)
      out ((u,next),τ) <->
      out = name_exception (λ _ : unit,7) expected ∧ u = final ∧
      next = prev ∧ frame Relay 11 σ τ.
  Proof.
    intros H Hlookup out u next τ.
    rewrite (mixed_relay _ _ _ _ _ _ H) (read_execution model _ _ Hlookup). tauto.
  Qed.
End Execution.
