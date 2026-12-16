From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFrame ExpressionCompiler FrameSteps SegmentEffect Block BlockControl BlockRuns.

(* With no initializers the block participant has exactly the public
   executions of the original expression participant. Both reject a
   successful scalar at the Python call boundary. *)
Lemma block_single_execution `{EqDecision Name} {W Id}
    (body : expression_body Name Id) (api : expression_runtime W Id) xs w out after :
  block_execution (Block [] body) api xs w out after <->
    frame_execution body api xs w out after.
Proof.
  rewrite /block_execution lower_single fmap_is_Some /frame_execution.
  destruct (lower_frame body xs) as [code|] eqn:Hlower; last naive_solver.
  destruct (lower_frame_valid _ _ _ Hlower) as (_ & _ & _ & Hinputs & Hcode).
  rewrite /evaluate_block /= (compile_return _ _ _ _ _ _ _ _ Hcode) Hinputs segment_possible.
  unfold segment_effect. split.
  - intros [_ (r & t & (k & Hsteps) & -> & ->)]. exists code, k.
    split; first done. by destruct out.
  - intros (actual & k & [= <-] & Hrun). split; first by exists code.
    exists (tagged_exit ObjectValue out), after. split; last done.
    exists k. by destruct out.
Qed.

Section Entry.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation m := (stack_semantics (mixed choose (block_participant api bodies) native)).

  Theorem executed_single key body f xs w out after :
    bodies key = Block [] body ->
    choose f xs w = PythonFrame key ->
    (call m f xs w out after <->
      frame_execution body (replace_calls api (call m)) xs w out after).
  Proof.
    intros Hbody Hentry.
    by rewrite (call_selected m _ _ _ _ Hentry) executed_block Hbody block_single_execution.
  Qed.
End Entry.
