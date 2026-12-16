From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack
  CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  FrameStackRuns StackWP StackRuns ForcedSteps.

Section Calls.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation trace := (forced (stack_sequence p)).
  Local Notation m := (stack_semantics p).
  Local Notation machine := (stack_language p).

  Lemma forced_call f xs w n out after :
    trace n (Dispatching f xs []) (w,None) (CallStack.Finished out) (after,pending out) ->
    effect_at (call m f xs) w out after.
  Proof.
    intros Htrace v final. rewrite -call_termination. split.
    - intros [k Hrun]. apply (forced_exact _ _ _ _ _ _ _ _ _ Htrace) in Hrun as (_ & -> & Hstate).
      by injection Hstate.
    - intros [-> ->]. exists n. by apply (forced_run (stack_sequence p)).
  Qed.

  (* Keep an independently verified postcondition such as liveness
     of caller and result roots. A single possible trace would not
     suffice to strengthen the postcondition for all outcomes. *)
  Lemma exact_call_post f xs w out after (P : api_result Id E -> W -> Prop) :
    effect_at (call m f xs) w out after ->
    adequate (Λ := machine) NotStuck (Dispatching f xs []) (w,None)
      (λ r σ, σ.2 = pending r ∧ call m f xs w r σ.1 ∧ P r σ.1) ->
    adequate (Λ := machine) NotStuck (Dispatching f xs []) (w,None)
      (λ r σ, r = out ∧ σ = (after,pending out) ∧ P r σ.1).
  Proof.
    intros Hact Hsafe. apply adequate_alt. intros threads [final err] Hrun.
    destruct (proj1 (adequate_alt _ _ _ _) Hsafe _ _ Hrun) as [Hresult Hprogress].
    split; last done. intros r rest Hdone.
    destruct (Hresult _ _ Hdone) as (He & Hcall & Hp).
    apply Hact in Hcall as [-> Hfinal]. cbn in He, Hfinal. by subst final err.
  Qed.
End Calls.

Section Python.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation actual := (replace_calls api (call (stack_semantics p))).

  Theorem forced_python_entry key f xs w n out after :
    choose f xs w = PythonFrame key ->
    forced (stack_sequence p) n (Dispatching f xs []) (w,None)
      (CallStack.Finished out) (after,pending out) ->
    effect_at (frame_execution (bodies key) actual xs) w out after.
  Proof.
    intros Hsel Htrace v final. rewrite -(executed_python choose api bodies native key f).
    rewrite -(call_selected (stack_semantics p) f xs w _ Hsel).
    by apply (forced_call _ _ _ _ _ _ _ Htrace).
  Qed.
End Python.
