From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl
  StackWP SortCheck FutureStack FutureRuns FutureFrame.

Section Program.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable full small : expression_runtime W Id.
  Local Notation program api := (mixed choose (frame_participant api bodies) native).
  Local Notation original := (stack_semantics (program full)).
  Local Notation calls := (call original).
  Local Notation start f xs := (Dispatching f xs []).

  Definition path_registry :=
    ∀ key f xs w, choose f xs w = PythonFrame key ->
      ∃ code, analyze_frame (bodies key) (length xs) = Some code ∧
        path_services full small calls (body_pool (bodies key)) (body_inputs xs) [] code w.

  Definition path_active (c : frame_code Id + C) σ :=
    match c with inl a => path_frame full small calls a σ | inr _ => True end.

  Lemma path_agreement : stack_agreement (program full) (program small) path_active.
  Proof.
    constructor.
    - done.
    - done.
    - intros [frame|code] σ act w Hactive; last done.
      split; intros (cmd & Hstep & ->); exists cmd; (split; last done);
        by apply (path_move full small calls _ _ _ _ Hactive).
  Qed.

  Hypothesis Hreg : path_registry.

  Lemma path_rules : future_rules (program full) path_active.
  Proof.
    constructor.
    - intros f xs w. cbn [begin_body mixed select start_mixed].
      destruct (choose f xs w) as [key| |] eqn:Hchoose; try done.
      destruct (Hreg key f xs w Hchoose) as (code & Hcheck & Hpath).
      apply analyze_frame_iff in Hcheck as [Hcode _].
      change (path_frame full small calls (start_frame (bodies key) xs) (w,None)).
      by rewrite (start_lowered _ _ _ Hcode).
    - intros [frame|code] σ act w Hactive (cmd & Hstep & ->).
      + have Hcmd := path_continues full small calls _ _ _ _ Hactive Hstep.
        by destruct cmd.
      + by destruct cmd.
  Qed.

  Theorem path_steps f xs w n κ ρ :
    nsteps (Λ:=stack_language (program full)) n ([start f xs],(w,None)) κ ρ <->
    nsteps (Λ:=stack_language (program small)) n ([start f xs],(w,None)) κ ρ.
  Proof. exact (future_steps _ _ _ path_rules path_agreement f xs w n κ ρ). Qed.

  Theorem path_calls f xs w out after :
    calls f xs w out after <-> call (stack_semantics (program small)) f xs w out after.
  Proof. exact (future_calls _ _ _ path_rules path_agreement f xs w out after). Qed.

  Theorem path_adequacy f xs w post :
    adequate (Λ:=stack_language (program full)) NotStuck (start f xs) (w,None) post <->
    adequate (Λ:=stack_language (program small)) NotStuck (start f xs) (w,None) post.
  Proof. exact (future_adequacy _ _ _ path_rules path_agreement f xs w post). Qed.
End Program.
