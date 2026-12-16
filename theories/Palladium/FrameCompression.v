From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import Language FrameExecution Expression
  ExpressionMachine ExpressionEffects ExpressionFrame FrameControl FrameOperands FrameSteps.

(* Compress one Request together with a result permitted by the
   abstract call semantics. This relation is only for comparison.
   The shared dispatcher runs step_frame directly. *)
Section Compression.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Local Notation state := (machine_state W Id).

  Inductive compressed_step : frame_code Id -> state -> frame_code Id -> state -> Prop :=
    | CompressedContinue c σ next err after :
        step_frame api c σ (Continue next err) after ->
        compressed_step c σ next (after,err)
    | CompressedCall c σ f xs saved w out after :
        step_frame api c σ (Request f xs saved) w ->
        call_object api f xs w out after ->
        compressed_step c σ (resume_frame saved out) (after,pending out).

  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation current := (FrameCode table inputs).
  Local Notation side := (expression_sequence api table inputs).
  Local Notation steps := (nsteps (Λ := expression_machine api table inputs)).

  Lemma expand_step p σ q τ :
    expression_step api table inputs p σ q τ ->
    compressed_step (current p) σ (current q) τ.
  Proof.
    destruct 1 as [stack op code w r after Ha|v w].
    - destruct (at_invocation (Evaluating stack (op :: code))) eqn:Hcall.
      + destruct op as [| | | | |argc| | |]; try discriminate.
        rewrite request_effect in Ha.
        destruct (decode_request argc stack) as [[[f xs] rest]|] eqn:Hd; last done.
        apply lift_value_exact in Ha as (out & Hrun & ->).
        apply decoded_operands in Hd as [-> ->]. rewrite -(request_resume f).
        replace (pending (tagged_exit ObjectValue out)) with (pending out) by (destruct out; done).
        eapply CompressedCall; last exact Hrun. apply FrameRequest.
      + apply CompressedContinue, FrameContinue; first done. by apply InvokeStep.
    - apply CompressedContinue, FrameContinue; first done. apply ReturnStep.
  Qed.

  Lemma compress_step p σ next τ :
    compressed_step (current p) σ next τ ->
    ∃ q, next = current q ∧ expression_step api table inputs p σ q τ.
  Proof.
    inversion 1 as [c σ0 dest err after Hcontinue|c σ0 f xs saved w out after Hreq Hrun]; subst.
    - inversion Hcontinue; subst. by eexists.
    - inversion Hreq; subst. rewrite (request_resume f xs).
      eexists. split; first done. apply invoke_step.
      exists (tagged_exit ObjectValue out), after.
      rewrite request_effect operands_decoded lift_value_exact. split; first by exists out.
      by destruct out.
  Qed.

  Theorem compress_iff p σ q τ :
    compressed_step (current p) σ (current q) τ <->
      expression_step api table inputs p σ q τ.
  Proof.
    split; last apply expand_step.
    intros Hstep. by apply compress_step in Hstep as (next & [= ->] & Hnext).
  Qed.

  (* The final Respond is explicit. A pending error must agree with
     the escaping exception. An unboxed scalar cannot leave a frame. *)
  Inductive control_run : frame_code Id -> state -> api_result Id Id -> W -> Prop :=
  | ControlReturn c σ out after :
      step_frame api c σ (Respond out) after -> control_run c σ out after
  | ControlMore c σ next τ out after :
      compressed_step c σ next τ -> control_run next τ out after ->
      control_run c σ out after.

  Lemma control_progress c σ out after :
    control_run c σ out after -> ∃ cmd w, step_frame api c σ cmd w.
  Proof.
    destruct 1 as [c σ out after Hresp|c σ next τ out after Hstep _]; first by eexists _, _.
    by destruct Hstep; eexists _, _.
  Qed.

  Theorem control_run_steps p σ out after :
    control_run (current p) σ out after <->
    ∃ k, steps k ([p],σ) [] ([Complete (tagged_exit ObjectValue out)],(after,pending out)).
  Proof.
    split.
    - remember (current p) as c. intros Hrun. revert p Heqc.
      induction Hrun as [c σ r w Hresp|c σ next τ r w Hstep _ IH]; intros p ->.
      + inversion Hresp; subst. exists 0. constructor.
      + destruct (compress_step _ _ _ _ Hstep) as (q & -> & Hmove).
        destruct (IH q eq_refl) as (k & Hrest). exists (S k).
        apply (sequential_more side). by exists q, τ.
    - intros (k & Hrun). induction k as [|k IH] in p, σ, Hrun |- *.
      + inversion Hrun; subst. apply ControlReturn, FrameRespond.
      + apply (sequential_more side) in Hrun as (q & τ & Hmove & Hrest).
        eapply ControlMore; [exact (expand_step _ _ _ _ Hmove)|by apply IH].
  Qed.
End Compression.

Theorem frame_execution_control `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    (body : expression_body Name Id) xs w out after :
  frame_execution body api xs w out after <->
  control_run api (start_frame body xs) (w,None) out after.
Proof.
  destruct (lower_frame body xs) as [code|] eqn:Hlower.
  - rewrite (start_lowered _ _ _ Hlower) control_run_steps. split.
    + intros (actual & k & Hcode & Hrun). replace code with actual by congruence. by exists k.
    + intros (k & Hrun). by exists code, k.
  - split; first by intros (actual & k & Hcode & _); congruence.
    intros Hrun. apply control_progress in Hrun as (cmd & final & Hstep).
    by eapply rejected_stuck in Hstep.
Qed.
