From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup HookOverride
  Interop NativeExamples CallStack Participants CallExecution ExceptionDelivery.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionMachine ExpressionTransition ExpressionFrame ExpressionHook
  ExpressionRelayHook FrameControl DeliveredRuns DeliveredAttributeWP StackProgram StackCallbacks.
From SnakeEyes.CAPI Require Import NativeMachine NativeDelivery NativeStart NativeInitialize
  NativeActivation NativeReclaim NativeFraming NativeUnchanged.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms MixedFrames.
From SnakeEyes.CPython Require Import VectorServices PendingFields ReplyService VectorProbeInstance ProbeRelay
  ProbeInstallation ProbeProgram ProbeTable DeliveryHeap DeliveryTable DeliverySafety.

Local Open Scope nat_scope.

Definition setter_delivery : delivery (observed * state) nat runtime_expr :=
  native_delivery deliver_error.
Definition delivery_frames model :=
  delivering setter_delivery (frame_participant (callback_interface model) callback_bodies).
Definition delivery_program s model :=
  mixed choose_entry (delivery_frames model) (probe_native s).

Definition reader_case (r : api_result nat nat) := r = Returned 6 ∨ r = Raised 7.

Definition reply_image s (r : api_result nat nat) :=
  match r with
  | Returned _ => delivery_heap s
  | Raised e => local_update (delivery_heap s) delivery_cell (val_of_loc NULL_loc)
      (object_value probe_pointers e)
  end.

Definition delivered_to s w r next (u : observed * state) :=
  u.1 = w ∧ u.2.(st_fntbl) = (delivery_table s).(st_fntbl) ∧
  extends_heap (reply_image s r) u.2.(st_heap) ∧
  next (keeps_base (reply_image s r)) (exit_value probe_pointers r) u.2.

Lemma reply_check s r σ :
  reader_case r -> extends_heap (reply_image s r) σ.(st_heap) ->
  test_ready probe_pointers probe_sites r σ.
Proof.
  intros [->| ->] H; last by apply (delivery_test s).
  split.
  - right. apply (growing_bounds _ _ _ _ H).
    exists 46,(Allocation 2144 16 true HeapAlloc). by vm_compute; repeat split.
  - apply (pending_grows _ _ _ _ _ _ H).
    apply (pending_grows _ _ _ _ _ _ (delivery_grows s)). right. apply ProbeStorage.reader_clear.
Qed.

(* The result checker runs only after delivery. A successful operation
   needs no native work. A fresh exception starts a real C call in
   the very heap containing the suspended dispatcher and its caller. *)
Lemma safe_reply s w r h next :
  reader_case r -> activation (delivery_heap s) h next ->
  delivery_post setter_delivery r (w,entry_state (delivery_table s) h)
    (delivered_to s w r next).
Proof.
  intros [->| ->] Hactive.
  - split; first done. split; first done. split.
    + exact (activated_extends _ _ _ (delivery_valid s) Hactive).
    + exact (activation_keeps_base _ _ (entry_state (delivery_table s) h) _
        (delivery_valid s) Hactive).
  - exact (native_delivery_safe deliver_error w (deliver_error 7)
      (entry_state (delivery_table s) h)
      (λ τ, τ.(st_fntbl) = (delivery_table s).(st_fntbl) ∧
       extends_heap (delivered_heap s) τ.(st_heap) ∧
       next (keeps_base (delivered_heap s)) (val_of_loc NULL_loc) τ)
      (deliver_seven s (entry_state (delivery_table s) h) next eq_refl Hactive)).
Qed.

Lemma reply_result s w r h next u :
  reader_case r -> activation (delivery_heap s) h next ->
  delivered_exit setter_delivery r (w,entry_state (delivery_table s) h) u ->
  delivered_to s w r next u.
Proof.
  intros Hcase Hactive Hexit. have H := safe_reply s w r h next Hcase Hactive.
  destruct r; first by cbn in Hexit; subst u. exact (delivery_result _ _ _ _ _ H Hexit).
Qed.

Section Calls.
  Variable s : probe_case.
  Variable model : lookup_model hook_world nat unit.
  Local Notation m := (stack_semantics (delivery_program s model)).
  Local Notation api := (callback_interface model).

  Lemma delivery_caller w r u :
    call m 10 [11] w r u -> call m 13 [10;11] w r u.
  Proof.
    apply (delivered_caller choose_entry api callback_bodies (probe_native s)
      setter_delivery 13 10 11 CallerFrame 14); [by destruct w as [[a log] σ]|done].
  Qed.

  Lemma delivery_reader log σ answer final u :
    let r := name_exception (λ _ : unit,7) answer in
    effect_at (get model Attribute 2 6) hook_start answer final ->
    delivered_exit setter_delivery r ((final,log),σ) u ->
    call m 11 [] ((hook_start,log),σ) r u.
  Proof.
    intros r Hget Hexit.
    refine (delivered_attribute choose_entry api callback_bodies (probe_native s) setter_delivery
      11 [] ReaderFrame (LoadConstant 0) (LoadNameLiteral 0) 2 6 ((hook_start,log),σ) r ((final,log),σ) u
      eq_refl compile_read eq_refl eq_refl eq_refl eq_refl _ Hexit).
    apply extend_exact, extend_exact, dynamic_attribute_at. exact Hget.
  Qed.
End Calls.
