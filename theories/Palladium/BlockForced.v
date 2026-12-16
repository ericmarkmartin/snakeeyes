From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl Segment Block BlockControl ForcedSteps.

Section Forced.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation frame := (FrameCode table inputs).
  Local Notation move := (step_block api).

  (* Transport all ordinary and invocation steps without reasoning
     again about operand decoding or the shape of the operand stack. *)
  Lemma unique_segment tail stack code σ act after :
    unique_step (step_frame api) (frame (Evaluating stack code)) σ act after ->
    unique_step move (frame (Evaluating stack code),tail) σ
      (map_command (keep_segment tail) (keep_segment tail) act) after.
  Proof.
    intros H cmd t. split.
    - intros (op & Hmove & ->). by apply H in Hmove as [-> ->].
    - intros [-> ->]. exists act. split; last done. by apply H.
  Qed.

  Lemma unique_store rest v w :
    unique_step move (frame (Complete (Returned v)),Some rest) (w,None)
      (Continue (begin_segments table (v :: inputs) rest) None) w.
  Proof.
    intros cmd t. split; [by intros [[= ->] ->]|by intros [-> ->]].
  Qed.

  Lemma unique_block_reply tail out w :
    tail = None ∨ (∃ e, out = Raised e) ->
    unique_step move (frame (Complete (tagged_exit ObjectValue out)),tail) (w,pending out)
      (Respond out) w.
  Proof.
    intros Hstop cmd t.
    have E : move (frame (Complete (tagged_exit ObjectValue out)),tail) (w,pending out) cmd t <->
      responds (tagged_exit ObjectValue out) (w,pending out) cmd t.
    { destruct out, tail; try done. naive_solver. }
    rewrite E. split.
    - intros (r & H & [= -> _] & ->). by destruct out, r; inversion H.
    - intros [-> ->]. by exists out.
  Qed.
End Forced.
