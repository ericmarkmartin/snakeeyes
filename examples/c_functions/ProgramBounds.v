From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds TraceBounds.

(* In some closed profiles the initial and final public states
   determine the native retain log and scratch-space requirement.
   Sequential calls compose by reusing the same physical slots. *)
Section Program.
  Context {W Aux Id : Type}.
  Variable syms : symbols.
  Variable allowed : W -> W -> Prop.
  Variable slots : W -> W -> nat.
  Variable record : W -> W -> Aux -> Aux.
  Local Notation V := ((W * Aux) * state)%type.
  Local Notation action := (effect V Id Id).
  Local Notation run := (program W Id Id).

  Definition program_bound (act : action) (public : run) :=
    ∀ w, let '(out,u) := public w in
      allowed w u ∧ ∀ log, trace_bound syms act (w,log) (slots w u) out (u,record w u log).

  Lemma program_redirect (act next : action) public :
    (∀ v r t, act v r t <-> next v r t) ->
    program_bound next public -> program_bound act public.
  Proof.
    intros Hstep H w. specialize (H w). destruct (public w) as [r u].
    split; first apply H. intros log.
    eapply trace_redirect; [intros σ; apply Hstep|apply H].
  Qed.

  Hypothesis follows : ∀ w v u, allowed w v -> allowed v u -> allowed w u.
  Hypothesis reused : ∀ w v u, allowed w v -> allowed v u ->
    slots w u = Nat.max (slots w v) (slots v u).
  Hypothesis appended : ∀ w v u, allowed w v -> allowed v u ->
    ∀ log, record w u log = record v u (record w v log).

  Theorem program_chain (step : action) (next : Id -> action) f k :
    program_bound step f -> (∀ x, program_bound (next x) (k x)) ->
    program_bound (chain step next) (bind f k).
  Proof.
    intros Hstep Hnext w. specialize (Hstep w). unfold bind.
    destruct (f w) as [[x|e] v]; destruct Hstep as [Hv Hrun].
    - specialize (Hnext x v). destruct (k x v) as [out u]. destruct Hnext as [Hu Hresume].
      split; first by eapply follows.
      intros log. rewrite (reused _ _ _ Hv Hu) (appended _ _ _ Hv Hu).
      eapply trace_continue; [apply Hrun|apply Hresume].
    - split; first done. intros log. by apply trace_stop, Hrun.
  Qed.
End Program.
