From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  FrameCompression.

Section Python.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).

  (* No specified call result is built into the machine. In the
     compressed expression semantics the call relation can instead
     be chosen to be precisely what this stack executes. *)
  Theorem python_runs c σ out after :
    body_run p (inl c) σ out after <-> control_run actual c σ out after.
  Proof.
    split.
    - remember (inl c) as q. intros Hbody. revert c Heqq.
      induction Hbody as [a s r u H|a s b u err r last H Hnext IH|
        a s f xs k u v mid r last H Hcall IHcall Hresume IH]; intros c ->;
        destruct H as ([q err'|g ys slot|reply] & Hstep & Hact); try discriminate.
      + injection Hact as <-. apply ControlReturn. by apply frame_independent.
      + injection Hact as -> ->. eapply ControlMore; last by eapply IH.
        apply CompressedContinue. by apply frame_independent.
      + injection Hact as <- <- ->.
        eapply ControlMore with (next:=resume_frame slot v) (τ:=(mid,pending v)).
        * eapply CompressedCall; last exact Hcall. by apply frame_independent.
        * by apply IH.
    - intros Hrun. induction Hrun as [c σ r w Hexit|c σ next τ r w Hstep _ IH].
      + constructor. exists (Respond r). split; last done. by apply frame_independent in Hexit.
      + destruct Hstep as [c σ q err u Hcont|c σ f xs k u v mid Hrequest Hcall].
        * eapply (BodyNext _ _ _ (inl q) u err); last exact IH.
          exists (Continue q err). split; last done. by apply frame_independent in Hcont.
        * eapply (BodyCall _ _ _ f xs (inl k) u v mid); [|exact Hcall|exact IH].
          exists (Request f xs k). split; last done. by apply frame_independent in Hrequest.
  Qed.

  Corollary executed_python key f xs w out after :
    enter m (PythonFrame key) f xs w out after <->
      frame_execution (bodies key) actual xs w out after.
  Proof. rewrite frame_execution_control. by apply python_runs. Qed.
End Python.
