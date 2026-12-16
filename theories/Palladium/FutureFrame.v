From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl FrameSteps FrameOperands FrameProjection.

Section Frame.
  Context {W Id : Type}.
  Variable full small : expression_runtime W Id.
  Variable calls : positional W Id Id.
  Local Notation actual := (replace_calls full calls).
  Local Notation run api := (instruction_effect api).

  (* An occurrence receives the actual operand identities. For every
     successful operation the rest of the code is checked in the new
     world. A pending exception abandons the remaining instructions. *)
  Fixpoint path_services table inputs stack code w : Prop :=
    match code with
    | [] => True
    | op :: rest =>
        (ordinary op ->
          run full table inputs op stack = run small table inputs op stack) ∧
        (∀ y t, run actual table inputs op stack w (Returned y) t ->
          path_services table inputs (y :: drop (arity op) stack) rest t)
    end.

  Definition path_process table inputs (p : expression_process Id) w :=
    match p with
    | Evaluating stack code => path_services table inputs stack code w
    | Complete _ => True
    end.
  Definition path_frame c (σ : W * option Id) :=
    path_process (frame_pool c) (frame_inputs c) (frame_process c) σ.1.
  Definition path_command cmd w :=
    match cmd with
    | Continue c err => path_frame c (w,err)
    | Request f xs k => ∀ r t, calls f xs w r t ->
        path_frame (resume_frame k r) (t,pending r)
    | Respond _ => True
    end.

  Lemma path_instruction table inputs p σ q τ :
    path_process table inputs p σ.1 -> at_invocation p = false ->
    (expression_step full table inputs p σ q τ <->
     expression_step small table inputs p σ q τ).
  Proof.
    intros Hp Ho. destruct p as [stack [|op code]|out].
    - split; inversion 1; subst; constructor.
    - destruct σ as [w [e|]]; first by split; inversion 1.
      have Hord : ordinary op by destruct op.
      by rewrite !invoke_step (proj1 Hp Hord).
    - by split; inversion 1.
  Qed.

  Lemma path_move c σ act t :
    path_frame c σ ->
    (step_frame full c σ act t <-> step_frame small c σ act t).
  Proof.
    intros Hc. split; intros Hstep; destruct Hstep.
    - eapply FrameContinue; first done. by apply path_instruction.
    - constructor.
    - constructor.
    - eapply FrameContinue; first done. by apply path_instruction.
    - constructor.
    - constructor.
  Qed.

  Lemma path_continues c σ act t :
    path_frame c σ -> step_frame full c σ act t -> path_command act t.
  Proof.
    intros Hactive Hstep. destruct Hstep as [table inputs p σ q t err Ho Hrun
      |table inputs f xs stack code w|table inputs out w].
    - inversion Hrun as [stack op code w r u Hr|v w]; subst; last done.
      destruct r as [y|e]; last done.
      have Hsame : run actual table inputs op stack = run full table inputs op stack by destruct op.
      apply (proj2 Hactive _ _). by rewrite Hsame.
    - intros [y|e] t Hcall; last done.
      have Hr : run actual table inputs (InvokeObject (length xs))
          (request_operands f xs stack) w (Returned (ObjectValue y)) t.
      { rewrite request_effect operands_decoded lift_value_exact. by exists (Returned y). }
      have Hrest := proj2 Hactive _ _ Hr.
      have Hlen : arity (InvokeObject (length xs)) = length (rev (ObjectValue <$> (f :: xs)))
        by rewrite length_rev length_fmap.
      by rewrite /request_operands Hlen drop_app_length in Hrest.
    - done.
  Qed.
End Frame.
