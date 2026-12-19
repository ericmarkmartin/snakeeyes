From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack Participants
  CallExecution ExceptionDelivery DeliveryRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl FrameDeliverySteps FrameCaller.

Section Runs.
  Context {W Id Frame Native A B Task : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body string Id.
  Variable native : participant W Id Id (option Native) A B.
  Variable d : delivery W Id Task.
  Local Notation python := (@frame_participant string String.string_dec W Id Frame api bodies).
  Local Notation p := (mixed choose (delivering d python) native).
  Local Notation m := (stack_semantics p).
  Local Notation body c := (body_run p (inl (inl c))).
  Local Notation next := (run_delivered_next choose python native d).

  Lemma delivered_load table inputs op v stack code w r u :
    arity op = 0 -> perform api table inputs op [] = succeed v ->
    body (FrameCode table inputs (Evaluating (v :: stack) code)) (w,None) r u ->
    body (FrameCode table inputs (Evaluating stack (op :: code))) (w,None) r u.
  Proof.
    intros Hl Hload Hnext.
    exact (next _ _ _ _ _ _ _ _
      (proj1 (frame_load_at api table inputs op v stack code w Hl Hload)) eq_refl Hnext).
  Qed.

  Lemma delivered_return table inputs w r :
    body (resume_frame (FrameSave table inputs [] []) r) (w,pending r) r w.
  Proof.
    have Hdone : body (FrameCode table inputs (Complete (tagged_exit ObjectValue r))) (w,pending r) r w
      := run_delivered_reply choose python native d _ _ _ _
      (proj1 (frame_answer_at api table inputs r w)).
    destruct r as [x|e]; last done.
    exact (next _ _ _ _ _ _ _ _ (proj1 (frame_return_at api table inputs (ObjectValue x) w))
      eq_refl Hdone).
  Qed.

  Theorem delivered_caller f fn x key code w r u :
    choose f [fn;x] w = PythonFrame key -> bodies key = caller_body code ->
    call m fn [x] w r u -> call m f [fn;x] w r u.
  Proof.
    intros Hsel Hb Hcall. rewrite (call_selected m _ _ _ _ Hsel).
    cbn [stack_semantics enter mixed begin_body start_mixed launch delivering frame_participant].
    rewrite Hb (start_lowered _ _ _ (lower_caller code fn x)).
    eapply (delivered_load _ _ _ (ObjectValue fn)); [done|done|].
    eapply (delivered_load _ _ _ (ObjectValue x)); [done|done|].
    exact (run_delivered_call choose python native d _ _ fn [x] _ w r u _ _
      (proj1 (frame_request_at api _ _ fn [x] [] [] w)) Hcall (delivered_return _ _ u r)).
  Qed.

  Definition delivered_exit (r : api_result Id Id) (w u : W) :=
    match r with
    | Returned _ => u = w
    | Raised e => delivery_path d (begin_delivery d e) w u
    end.

  Lemma delivered_final table inputs op stack w r after u :
    at_invocation (Evaluating stack [op]) = false ->
    arity op = List.length stack ->
    effect_at (instruction_effect api table inputs op stack) w (tagged_exit ObjectValue r) after ->
    delivered_exit r after u ->
    body (FrameCode table inputs (Evaluating stack [op])) (w,None) r u.
  Proof.
    intros Hplain Hlen Hact Hexit.
    have H := proj1 (frame_operation_at api table inputs stack op [] w _ _ Hplain Hact).
    destruct r as [x|e].
    - rewrite /expression_next /= Hlen drop_all in H.
      exact (next _ _ _ _ _ _ _ _ H Hexit (delivered_return table inputs u (Returned x))).
    - exact (next _ _ _ _ _ _ _ _ H Hexit (delivered_return table inputs u (Raised e))).
  Qed.

  Theorem delivered_attribute f xs key receiver name x k w r after u :
    let table := body_pool (bodies key) in let inputs := body_inputs xs in
    choose f xs w = PythonFrame key ->
    lower_frame (bodies key) xs = Some [receiver;name;LookupAttribute] ->
    arity receiver = 0 -> perform api table inputs receiver [] = succeed (ObjectValue x) ->
    arity name = 0 -> perform api table inputs name [] = succeed (ObjectValue k) ->
    effect_at (lookup_field api x k) w r after -> delivered_exit r after u ->
    call m f xs w r u.
  Proof.
    intros table inputs Hsel Hcode Hr Hx Hn Hk Hact Hpath.
    rewrite (call_selected m _ _ _ _ Hsel).
    cbn [stack_semantics enter mixed begin_body start_mixed launch delivering frame_participant].
    rewrite (start_lowered _ _ _ Hcode).
    apply (delivered_load _ _ _ _ _ _ _ _ _ Hr Hx).
    apply (delivered_load _ _ _ _ _ _ _ _ _ Hn Hk).
    eapply delivered_final; [done|done| |exact Hpath].
    exact (lift_value_at _ _ _ _ _ Hact).
  Qed.
End Runs.
