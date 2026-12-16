From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects ExpressionFrame
  FrameControl StackWP ForcedSteps ForcedFrame ForcedStack.

(* Returning an object takes one step to pop the single result and
   one to answer the caller. On error the instruction itself has
   already finished the frame. Only the response remains. *)
Definition response_steps {Id E} (r : api_result Id E) :=
  match r with Returned _ => 2 | Raised _ => 1 end.
Definition completed_operation {Id} (r : api_result Id Id) :=
  match r with
  | Returned x => Evaluating [ObjectValue x] []
  | Raised err => Complete (Raised err)
  end.

Section Return.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation trace := (forced (stack_sequence p)).
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation entry q := (Executing (inl (FrameCode table inputs q))).

  Lemma force_response ks out w :
    trace (response_steps out) (entry (completed_operation out) ks) (w,pending out)
      (Returning out ks) (w,pending out).
  Proof.
    destruct out as [x|e].
    - eapply force_python; first apply unique_result.
      eapply force_python; first apply (unique_response _ _ _ (Returned x) w).
      constructor.
    - eapply force_python; first apply (unique_response _ _ _ (Raised e) w).
      constructor.
  Qed.

  Lemma force_return_instruction ks stack op w out after :
    length stack = arity op ->
    at_invocation (Evaluating stack [op]) = false ->
    effect_at (instruction_effect api table inputs op stack) w
      (tagged_exit ObjectValue out) after ->
    trace (S (response_steps out)) (entry (Evaluating stack [op]) ks) (w,None)
      (Returning out ks) (after,pending out).
  Proof.
    intros Hlen Hordinary Hact. eapply force_python; first by eapply unique_instruction.
    have Hdrop : drop (arity op) stack = [] by rewrite -Hlen drop_all.
    destruct out as [x|e]; cbn [transfer map_command expression_next tagged_exit];
      try rewrite Hdrop; apply force_response.
  Qed.

  Lemma force_tail_resume ks out w :
    trace (S (response_steps out))
      (Returning out (inl (FrameSave table inputs [] []) :: ks)) (w,pending out)
      (Returning out ks) (w,pending out).
  Proof.
    apply (force_resume p _ _ w out). destruct out; apply force_response.
  Qed.

  (* A failure of an inner call abandons the remaining instructions,
     including operations that would otherwise have side effects. *)
  Lemma force_error_resume ks stack code e w :
    trace 2 (Returning (Raised e) (inl (FrameSave table inputs stack code) :: ks)) (w,Some e)
      (Returning (Raised e) ks) (w,Some e).
  Proof.
    apply (force_resume p _ _ w (Raised e)). exact (force_response ks (Raised e) w).
  Qed.
End Return.
