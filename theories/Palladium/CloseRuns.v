From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame FrameSteps
  Block BlockControl BlockRuns BlockExact CloseArguments.

Section Calls.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Implicit Types b closed : local_block Name Id.

  Lemma closed_execution b slots captured closed xs w out after :
    close_arguments b slots = Some (captured,closed) ->
    (block_execution closed api xs w out after <->
     block_execution b api (captured ++ xs) w out after).
  Proof.
    intros Hclose. rewrite /block_execution (closed_lower _ _ _ _ _ Hclose)
      (closed_source _ _ _ _ _ _ _ _ _ Hclose) fmap_is_Some. done.
  Qed.

  Context {Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable bodies : Frame -> local_block Name Id.
  Variable native : participant W Id Id (option Native) A B.
  Local Notation m := (stack_semantics (mixed choose (block_participant api bodies) native)).
  Local Notation actual := (replace_calls api (call m)).

  Theorem exact_closed key f xs w out after b slots captured :
    let body := returning b in
    close_arguments b slots = Some (captured,bodies key) ->
    choose f xs w = PythonFrame key ->
    is_Some (lower_block b (captured ++ xs)) ->
    bindings_at actual (body_pool body) (body_statement body) (initializers b)
      (body_locals body (captured ++ xs)) w (tagged_exit ObjectValue out) after ->
    effect_at (call m f xs) w out after.
  Proof.
    intros body Hclose Hentry Hlower Hexact. apply (exact_block choose api bodies native key).
    - exact Hentry.
    - by rewrite (closed_lower _ _ _ _ _ Hclose) fmap_is_Some.
    - intros mode post. eapply iff_trans; first exact (closed_source actual mode _ _ _ _ xs w post Hclose).
      apply Hexact.
  Qed.
End Calls.
