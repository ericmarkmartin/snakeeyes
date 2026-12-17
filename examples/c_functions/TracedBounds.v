From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds TraceBounds.

Local Open Scope nat_scope.

(* A trace of sequential native leaves records one event per call.
   A nonempty trace needs capacity for one such leaf, reused between
   calls. No trace means even the private allocation history is fixed.
   This profile does not count native entries held across callbacks. *)
Section Program.
  Context {W Event Id : Type}.
  Variable syms : symbols.
  Local Notation V := (W * list Event)%type.
  Local Notation action := (effect (V * state) Id Id).
  Local Notation run := (program V Id Id).

  Definition leaf_space (events : list Event) : nat :=
    match events with [] => 0 | _ => 1 end.

  Lemma leaf_space_append ys xs :
    leaf_space (ys ++ xs) = Nat.max (leaf_space xs) (leaf_space ys).
  Proof. by destruct xs, ys. Qed.

  Definition traced (act : action) (schedule : run) :=
    ∀ w log, let '(out,(u,next)) := schedule (w,log) in
      ∃ added, next = added ++ log ∧ trace_bound syms act (w,log) (leaf_space added) out (u,next).

  Lemma traced_redirect (act next : action) schedule :
    (∀ v r t, act v r t <-> next v r t) ->
    traced next schedule -> traced act schedule.
  Proof.
    intros Hstep H w log. specialize (H w log).
    destruct (schedule (w,log)) as [r [u tail]]. destruct H as (added & Hlog & Hb).
    exists added. split; first done. eapply trace_redirect; [intros σ; apply Hstep|exact Hb].
  Qed.

  Lemma traced_bind (step : action) (next : Id -> action) f k :
    traced step f -> (∀ x, traced (next x) (k x)) ->
    traced (chain step next) (bind f k).
  Proof.
    intros H Hk w log. specialize (H w log). unfold bind.
    destruct (f (w,log)) as [[x|e] [v l]]; destruct H as (xs & Heq & Hfirst).
    - specialize (Hk x v l). destruct (k x (v,l)) as [r [u final]].
      destruct Hk as (ys & H2 & Hrest). exists (ys ++ xs). split.
      + by rewrite H2 Heq app_assoc.
      + rewrite leaf_space_append. eapply trace_continue; [exact Hfirst|exact Hrest].
    - exists xs. split; first done. by apply trace_stop.
  Qed.

  (* A postprocessor may select a default or propagate an exception.
     The premise requires every outcome, including a suppressed error,
     to retain the actual world's effects and the same C state. *)
  Lemma traced_map (act step : action) f (g : api_result Id Id -> api_result Id Id) :
    (∀ v r t, act v r t <-> ∃ q, step v q t ∧ r = g q) ->
    traced step f -> traced act (λ v, let '(q,t) := f v in (g q,t)).
  Proof.
    intros Hmap H w log. specialize (H w log).
    destruct (f (w,log)) as [out [u tail]]. destruct H as (events & Hlog & Hbound & Hz).
    exists events. split; first done. split.
    - intros σ Hlink. destruct (Hbound _ Hlink) as [Hall Hrun]. split.
      + intros r v τ. rewrite Hmap. intros (q & Hq & ->).
        destruct (Hall q v τ Hq) as [-> Hpost]. done.
      + intros Hcap. destruct (Hrun Hcap) as (τ & Hq & Hpres).
        exists τ. split; last done. rewrite Hmap. by exists out.
    - intros Hzero σ r t. rewrite Hmap. split.
      + intros (q & Hq & ->). apply (Hz Hzero σ) in Hq as [-> ->]. done.
      + intros [-> ->]. exists out. by rewrite (Hz Hzero σ).
  Qed.
End Program.
