From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeStack CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl StackWP StackProgram ForcedSteps ForcedStack ForcedFrame
  ForcedSafety SavedGlobalModel SavedGlobalProgram SavedGlobalSteps SavedGlobalRuns
  ServiceUse ServiceFrame ServiceStack ServiceRuns.

(* Exact dependencies for the outer call and its nested switch.
   Neither the global result nor the descriptor result is fixed by
   the plan. The trace will actually reach both operations. *)
Section Required.
  Variable allow : service_use nat -> bool.
  Local Notation api := (restrict_runtime allow binding_api).
  Local Notation p := (stack_program global_dispatch api global_bodies 7).
  Local Notation start := (Dispatching 10 outer_args []).
  Local Notation caller := (FrameCode target_table (body_inputs outer_args)).
  Local Notation trace := (forced (stack_sequence p)).
  Local Notation obj := ObjectValue.
  Local Ltac push w x := eapply force_python;
    [eapply unique_instruction with (out:=Returned (obj x)) (after:=w); done|].

  Lemma global_registry_iff :
    registry_installed allow global_dispatch global_bodies <->
      allow (GlobalRead 12) = true ∧ allow (AttributeRead 2 13) = true.
  Proof.
    split.
    - intros H.
      have Hglobal := H Outer 10 outer_args EchoInstalled eq_refl.
      have Hattr := H Switch 3 [2] EchoInstalled eq_refl.
      change (allow (GlobalRead 12) && (allow (GlobalRead 12) && true) = true) in Hglobal.
      change (allow (AttributeRead 2 13) && true = true) in Hattr.
      by rewrite !Bool.andb_true_iff in Hglobal, Hattr; naive_solver.
    - intros [Hglobal Hattr] key f xs w Hselect. apply global_python in Hselect.
      destruct key; destruct Hselect as [_ Hxs].
      + subst xs. change (allow (GlobalRead 12) && (allow (GlobalRead 12) && true) = true).
        by rewrite Hglobal.
      + subst xs. change (allow (AttributeRead 2 13) && true = true). by rewrite Hattr.
      + by rewrite /installed_body /service_plan Hxs.
  Qed.

  Lemma before_global w :
    let rest := [ReadLocal 1; ReadLocal 0; ReadLocal 1; InvokeObject 1] ++
      saved_code (after_switch (selected_target w)) in
    trace 2 start (w,None)
      (Executing (inl (caller (Evaluating [obj 12] (ResolveGlobal :: rest)))) []) (w,None).
  Proof. intros rest. apply force_dispatch. push w 12. constructor. Qed.

  Lemma before_trigger w :
    allow (GlobalRead 12) = true ->
    trace 10 start (w,None)
      (Executing (inl (FrameCode trigger_table (body_inputs [2])
        (Evaluating [obj 13;obj 2] [LookupAttribute])))
        [suspended (after_switch (selected_target w))]) (w,None).
  Proof.
    intros Hglobal. apply force_dispatch. push w 12. eapply force_python.
    { eapply unique_instruction with (out:=Returned (obj (selected_target w))) (after:=w); first done.
      change (effect_at (lift_value ObjectValue
        (enable_service allow (GlobalRead 12) (read_target 12))) w (Returned (obj (selected_target w))) w).
      rewrite /enable_service Hglobal. exact (lift_value_at ObjectValue _ _ _ _ (target_at w)). }
    push w 2. push w 3. push w 2. eapply force_python.
    { apply (unique_request api target_table (body_inputs outer_args) 3 [2]
        [obj 2;obj (selected_target w)] (saved_code (after_switch (selected_target w))) w). }
    apply force_dispatch. push w 2. push w 13. constructor.
  Qed.

  Theorem global_required w post :
    adequate (Λ:=stack_language p) NotStuck start (w,None) post ->
    registry_installed allow global_dispatch global_bodies.
  Proof.
    intros Hsafe. apply global_registry_iff.
    destruct (allow (GlobalRead 12)) eqn:Hglobal.
    - split; first done. destruct (allow (AttributeRead 2 13)) eqn:Hattr; first done.
      exfalso. revert Hsafe. eapply blocked_instruction; [exact (before_trigger w Hglobal)|done|].
      intros r t Hrun. apply lift_value_exact in Hrun as (out & Ha & _).
      change (enable_service allow (AttributeRead 2 13) (lookup_field binding_api 2 13)
        w out t) in Ha. by rewrite /enable_service Hattr in Ha.
    - exfalso. revert Hsafe. eapply blocked_instruction; [exact (before_global w)|done|].
      intros r t Hrun. apply lift_value_exact in Hrun as (out & Ha & _).
      change (enable_service allow (GlobalRead 12) (read_target 12) w out t) in Ha.
      by rewrite /enable_service Hglobal in Ha.
  Qed.

  Theorem global_safety_iff w post :
    adequate (Λ:=stack_language p) NotStuck start (w,None) post <->
    registry_installed allow global_dispatch global_bodies ∧
    adequate (Λ:=stack_language binding_program) NotStuck start (w,None) post.
  Proof.
    split.
    - intros Hsafe. have Hinstalled := global_required _ _ Hsafe. split; first done.
      by apply (restricted_adequacy allow global_dispatch global_bodies
        (callbacks (reject_call 7)) Hinstalled binding_api).
    - intros [Hinstalled Hsafe]. by apply (restricted_adequacy allow global_dispatch global_bodies
        (callbacks (reject_call 7)) Hinstalled binding_api).
  Qed.
End Required.
