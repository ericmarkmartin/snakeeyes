From iris.program_logic Require Import language.
From SnakeEyes.Palladium Require Import Lockstep SequentialEmbedding.

(* Package a starting instruction with the machine which executes it.
   The state type is common to all jobs, including the indicator. *)
Record sequential_job (State R : Type) := Job {
  job_code : Type;
  job_machine : sequential job_code R State;
  job_start : job_code
}.
Arguments Job {State R job_code} _ _.
Arguments job_code {State R} _.
Arguments job_machine {State R} _.
Arguments job_start {State R} _.

(* The phase tag stores the suspended operands of a protocol. Each
   tag determines a result type and an implementation. A single
   explicit step routes the result and preserves the whole state. *)
Section Protocol.
  Context {State Label Out : Type}.
  Variable answer : Label -> Type.
  Variable job : ∀ tag, sequential_job State (answer tag).
  Variable next : ∀ tag, answer tag -> Out + Label.
  Local Notation code tag := (job_code (job tag)).
  Local Notation inner tag := (job_machine (job tag)).

  Inductive phase_control :=
    | InPhase (tag : Label) (term : code tag)
    | ProtocolDone (out : Out).

  Definition phase_start tag := InPhase tag (job_start (job tag)).
  Definition dispatch_phase (choice : Out + Label) :=
    match choice with inl out => ProtocolDone out | inr tag => phase_start tag end.
  Definition phase_result p := match p with ProtocolDone out => Some out | _ => None end.

  Definition phase_step p (σ : State) q (τ : State) :=
    match p with
    | ProtocolDone _ => False
    | InPhase tag term =>
        match result_of (inner tag) term with
        | Some value => q = dispatch_phase (next tag value) ∧ τ = σ
        | None => ∃ u, advance (inner tag) term σ u τ ∧ q = InPhase tag u
        end
    end.

  Lemma phase_laws : LanguageMixin ProtocolDone phase_result (quiet phase_step).
  Proof.
    constructor; first done.
    - intros [tag term|out] v Hv; try done. by injection Hv as ->.
    - by intros [tag term|out] σ κ q τ forks (_ & _ & Hmove).
  Qed.

  Definition phase_machine := Sequential ProtocolDone phase_result phase_step phase_laws.

  Lemma phase_context tag :
    sequential_context (inner tag) phase_machine (InPhase tag).
  Proof.
    constructor; first done.
    - intros p σ q τ Hstep. have Hactive : result_of (inner tag) p = None.
      { eapply (val_stuck (Λ:=sequential_language (inner tag)) p σ [] q τ []). done. }
      change (phase_step (InPhase tag p) σ (InPhase tag q) τ).
      rewrite /phase_step Hactive. by exists q.
    - intros p σ d τ Hactive H.
      change (phase_step (InPhase tag p) σ d τ) in H.
      rewrite /phase_step Hactive in H. destruct H as (u & Hstep & ->). by exists u.
  Qed.

  Lemma phase_return tag value σ q τ :
    advance phase_machine (InPhase tag (result_term (inner tag) value)) σ q τ <->
      q = dispatch_phase (next tag value) ∧ τ = σ.
  Proof.
    have Hvalue : result_of (inner tag) (result_term (inner tag) value) = Some value :=
      to_of_val (Λ:=sequential_language (inner tag)) value.
    by cbn [advance phase_machine phase_step]; rewrite Hvalue.
  Qed.
End Protocol.
Arguments InPhase {State Label Out answer job} _ _.
Arguments ProtocolDone {State Label Out answer job} _.
