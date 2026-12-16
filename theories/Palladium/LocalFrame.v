From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  OpenExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  FrameCompression Invocation.

(* Keep the relation for nested requests abstract. A local proof
   applies to an entry reached by any caller, including a caller
   suspended in a different language. *)
Section Local.
  Context `{EqDecision Name} {W Id Frame : Type}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable calls : positional W Id Id.
  Local Notation python := (frame_participant api bodies).
  Local Notation actual := (replace_calls api calls).

  Theorem local_python c σ out after :
    local_run python calls c σ out after <-> control_run actual c σ out after.
  Proof.
    split.
    - induction 1 as [c σ r u H|c σ q u err r z H _ IH|
        c σ f xs k u r mid v z H Hcall _ IH].
      + constructor. by apply frame_independent.
      + eapply ControlMore; last exact IH. apply CompressedContinue. by apply frame_independent.
      + eapply ControlMore with (next:=resume_frame k r) (τ:=(mid,pending r));
          last exact IH.
        eapply CompressedCall; last exact Hcall. by apply frame_independent.
    - induction 1 as [c σ r w H|c σ q τ r w Hstep _ IH].
      + constructor. by apply frame_independent in H.
      + destruct Hstep as [c σ q err u H|c σ f xs k u v mid H Hcall].
        * eapply LocalNext; last exact IH. by apply frame_independent in H.
        * eapply LocalRequest; [|exact Hcall|exact IH]. by apply frame_independent in H.
  Qed.

  Theorem local_frame key f xs w out after :
    local_entry python calls key f xs w out after <->
    frame_execution (bodies key) actual xs w out after.
  Proof. rewrite frame_execution_control. apply local_python. Qed.

  Context {Native C D : Type}.
  Variable native : participant W Id Id (option Native) C D.

  Corollary invoke_frame key f xs w out after :
    invoke_body python native calls (PythonFrame key) f xs w out after <->
    frame_execution (bodies key) actual xs w out after.
  Proof. apply (local_frame key f). Qed.
End Local.
