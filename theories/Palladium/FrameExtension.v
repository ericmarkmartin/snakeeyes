From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine FrameControl FrameSteps
  ExpressionProduct FrameProduct.

Section Extension.
  Context {W Id S : Type}.
  Variable api : expression_runtime W Id.
  Local Notation larger := (extend_expression S api).
  Local Notation calls := (call_object larger).

  Lemma expression_step_product table inputs p w s err q u t err' :
    expression_step larger table inputs p ((w,s),err) q ((u,t),err') <->
      expression_step api table inputs p (w,err) q (u,err') ∧ t = s.
  Proof.
    apply (product_step api calls). destruct p as [stack code|r]; last done.
    apply Forall_forall. intros op _. by destruct op.
  Qed.

  (* InvokeObject still makes a request. The nested computation is
     free to use the extra state and is handled by the stack proof. *)
  Lemma frame_step_product c w s err op u t :
    step_frame larger c ((w,s),err) op (u,t) <->
    step_frame api c (w,err) op u ∧ t = s.
  Proof.
    split.
    - inversion 1; subst; try by split; constructor.
      match goal with H : expression_step _ _ _ _ _ _ _ |- _ =>
        apply expression_step_product in H as [H ->] end.
      split; last done. by constructor.
    - intros [H ->]. inversion H; subst; try by constructor.
      apply FrameContinue; first done. by apply expression_step_product.
  Qed.
End Extension.
