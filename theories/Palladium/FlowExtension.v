From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionProduct
  FrameControl FrameExtension BlockControl ParticipantExtension Flow FlowControl.

Section Product.
  Context {W Id S : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Local Notation larger := (extend_expression S api).

  Lemma flow_step_product c w s err op u t :
    step_flow larger boolean c ((w,s),err) op (u,t) <->
    step_flow api boolean c (w,err) op u ∧ t = s.
  Proof.
    destruct c as [[table inputs [stack code|r]] path].
    - cbn [step_flow frame_process fst]. split.
      + intros (cmd & Hmove & ->). apply frame_step_product in Hmove as [Hmove ->].
        split; last done. by exists cmd.
      + intros [(cmd & Hmove & ->) ->]. exists cmd. split; last done.
        by apply frame_step_product.
    - destruct path, r; cbn [step_flow]; unfold responds; naive_solver.
  Qed.

  (* The Boolean classifier concerns identities, while the expression
     producing the test object can reenter an arbitrary native binding. *)
  Theorem extension_flow `{EqDecision Name} {Frame}
      (bodies : Frame -> Flow.routine Name Id) :
    participant_extension fst same_private (flow_participant api boolean bodies)
      (flow_participant larger boolean bodies).
  Proof.
    constructor; try done. intros c [w s] e op [u t]. by apply flow_step_product.
  Qed.
End Product.
