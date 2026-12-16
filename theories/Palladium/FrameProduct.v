From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Language Lockstep FrameExecution Expression
  ExpressionMachine ExpressionFrame FrameSteps ExpressionProduct.

Section Runs.
  Context {W Id S : Type}.
  Variable api : expression_runtime W Id.
  Variable calls : Id -> list Id -> effect (W * S) Id Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation ext := (replace_calls (extend_expression S api) calls).
  Local Notation move api := (expression_step api table inputs).
  Local Notation seq api := (expression_sequence api table inputs).
  Local Notation steps api := (nsteps (Λ:=expression_machine api table inputs)).
  Local Notation compatible := (compatible_operation api calls).

  Definition passes (process : expression_process Id) :=
    match process with
    | Complete _ => True
    | Evaluating _ code => Forall compatible code
    end.

  Lemma passing_step p w err q u err' :
    passes p -> move api p (w,err) q (u,err') -> passes q.
  Proof.
    intros H Hstep. inversion Hstep; subst; last done.
    match goal with r : api_result _ _ |- _ => destruct r end; last done.
    by inversion H.
  Qed.

  Lemma product_step p w s err q u t err' :
    passes p ->
    move ext p ((w,s),err) q ((u,t),err') <->
      move api p (w,err) q (u,err') ∧ t = s.
  Proof.
    intros Hp. split.
    - intros H. inversion H as [stack op code w' r after Hrun|]; subst.
      + inversion Hp as [|? ? Hop Hcode]; subst.
        apply (extend_instruction api calls table inputs _ _ Hop) in Hrun as [Hrun ->].
        split; [by constructor|done].
      + split; [constructor|done].
    - intros [H ->]. inversion H as [stack op code w' r after Hrun|]; subst.
      + inversion Hp as [|? ? Hop Hcode]; subst. constructor.
        by apply (extend_instruction api calls table inputs _ _ Hop).
      + constructor.
  Qed.

  (* Exact preservation of the instruction count as well as all
     intermediate and terminal observations, including pending errors. *)
  Theorem product_steps n p w s err q u t err' :
    passes p ->
    steps ext n ([p],((w,s),err)) [] ([q],((u,t),err')) <->
      steps api n ([p],(w,err)) [] ([q],(u,err')) ∧ t = s.
  Proof.
    revert p w err. induction n as [|n IH]; intros p w err Hp.
    - split; [by inversion 1; subst; split; constructor|].
      intros [H ->]. by inversion H; subst; constructor.
    - rewrite (sequential_more (seq ext)) (sequential_more (seq api)).
      split.
      + intros (r & [[v z] e] & Hstep & Hsteps).
        apply (product_step _ _ _ _ _ _ _ _ Hp) in Hstep as [Hstep ->].
        apply IH in Hsteps as [Hsteps ->]; last by eapply passing_step.
        split; last done. by exists r,(v,e).
      + intros [(r & [v e] & Hstep & Hsteps) ->].
        exists r,((v,s),e). split.
        * by apply product_step.
        * apply IH; first by eapply passing_step. done.
  Qed.
End Runs.

Lemma frame_product `{EqDecision Name} {W Id S : Type}
    (body : expression_body Name Id) (api : expression_runtime W Id)
    (calls : Id -> list Id -> effect (W * S) Id Id) xs code :
  lower_frame body xs = Some code ->
  Forall (compatible_operation api calls) code ->
  extends_effect (frame_execution body api xs)
    (frame_execution body (replace_calls (extend_expression S api) calls) xs).
Proof.
  intros Hlower Hops w s r u t. unfold frame_execution.
  split.
  - intros (code' & k & Hcode & Hrun). replace code' with code in Hrun by congruence.
    apply (product_steps api calls _ _ k (Evaluating [] code) _ _ _ _ _ _ _ Hops) in Hrun as [Hrun ->].
    split; last done. by exists code,k.
  - intros [(code' & k & Hcode & Hrun) ->]. replace code' with code in Hrun by congruence.
    exists code,k. split; first done. by apply (product_steps api calls).
Qed.
