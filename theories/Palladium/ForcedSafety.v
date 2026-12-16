From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Lockstep Expression ExpressionMachine ExpressionFrame
  FrameControl FrameSteps StackWP ForcedSteps.

(* Exhibiting a reachable stuck point rules out any NotStuck
   postcondition, including the weakest one. *)
Lemma forced_blocked {T V S} (m : sequential T V S) n p σ q τ post :
  forced m n p σ q τ ->
  result_of m q = None ->
  (∀ next after, ¬ advance m q τ next after) ->
  ¬ adequate (Λ:=sequential_language m) NotStuck p σ post.
Proof.
  intros Hrun Hresult Hblock Had.
  have Hrtc : rtc (erased_step (Λ:=sequential_language m)) ([p],σ) ([q],τ).
  { apply erased_steps_nsteps. exists n, []. by apply forced_run. }
  destruct (adequate_not_stuck _ _ _ _ Had _ _ q eq_refl Hrtc (ltac:(by left)))
    as [[r Hr]|(κ & u & t & forks & _ & _ & H)].
  - change (result_of m q = Some r) in Hr. congruence.
  - by apply (Hblock u t).
Qed.

Section Frame.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).

  Lemma blocked_instruction n q σ ks table inputs stack op rest w post :
    forced (stack_sequence p) n q σ
      (Executing (inl (FrameCode table inputs (Evaluating stack (op::rest)))) ks) (w,None) ->
    at_invocation (Evaluating stack (op::rest)) = false ->
    (∀ r after, ¬ instruction_effect api table inputs op stack w r after) ->
    ¬ adequate (Λ:=stack_language p) NotStuck q σ post.
  Proof.
    intros Hprefix Ho Hblock. apply (forced_blocked _ _ _ _ _ _ _ Hprefix); first done.
    intros next t Hmove. apply executing_step in Hmove as (a & u & (cmd & Hcmd & _) & _).
    apply ordinary_frame in Hcmd as (proc & err & Hstep & _); last done.
    apply invoke_step in Hstep as (r & after & Hrun & _). by apply (Hblock r after).
  Qed.
End Frame.
