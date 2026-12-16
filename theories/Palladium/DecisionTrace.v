From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Language Lockstep FrameExecution FixedFrame Decision.

(* A branch costs one runtime transition, even when the operation
   mutates the graph before raising. At a leaf use the original
   frame's executions, without an administrative step. *)
Section Trace.
  Context {W Id Slot Label F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Local Definition side := Sequential Finished finished (transition m) (language_laws m).
  Local Notation prefix := (decision_sequence m ask).
  Local Notation steps := (nsteps (Λ := decision_machine m ask)).

  Definition decision_run p σ k out τ := steps k ([p],σ) [] ([decision_value out],τ).

  Lemma body_run p σ k out τ :
    decision_run (Executing p) σ k out τ <-> frame_steps m p σ k (Finished out) τ.
  Proof.
    revert p σ. induction k as [|k IH]; intros p σ.
    - split; inversion 1; subst; constructor.
    - rewrite /decision_run /frame_steps (sequential_more prefix) (sequential_more side).
      split.
      + intros (q & υ & Hnext & Hrest).
        apply executing_step in Hnext as (next & -> & Hstep).
        exists next, υ. split; first exact Hstep. by apply IH.
      + intros (q & υ & Hstep & Hrest). exists (Executing q), υ.
        split; first by constructor. by apply IH.
  Qed.

  Lemma test_run xs zs test i x yes no w k out τ :
    xs !! i = Some x ->
    (decision_run (Deciding xs zs test i yes no) (w,None) k out τ <->
      ∃ r after n, k = S n ∧ ask test x w r after ∧
        decision_run (decided xs zs yes no r) (after,pending r) n out τ).
  Proof.
    intros Hi. destruct k as [|k].
    - split; first inversion 1. by intros (? & ? & ? & H & _).
    - rewrite {1}/decision_run (sequential_more prefix). split.
      + intros (q & υ & Hnext & Hrest).
        apply (deciding_step _ _ _ _ _ _ _ _ _ _ _ _ Hi)
          in Hnext as (r & after & Ha & -> & ->). by exists r, after, k.
      + intros (r & after & n & [= ->] & Ha & Hrest).
        exists (decided xs zs yes no r), (after,pending r). split; last done.
        by eapply AskStep.
  Qed.

  Definition fixed_decision p σ n out τ := ∀ k result final,
    decision_run p σ k result final <-> k = n ∧ result = out ∧ final = τ.

  Lemma fixed_body p σ n out τ :
    fixed_frame m p σ n out τ -> fixed_decision (Executing p) σ n out τ.
  Proof. intros Hbody k result final. rewrite body_run. apply Hbody. Qed.

  Lemma fixed_test xs zs test i x yes no w r after n out τ :
    xs !! i = Some x ->
    (∀ v mid, ask test x w v mid <-> v = r ∧ mid = after) ->
    fixed_decision (decided xs zs yes no r) (after,pending r) n out τ ->
    fixed_decision (Deciding xs zs test i yes no) (w,None) (S n) out τ.
  Proof.
    intros Hi Hask Hnext k result final.
    rewrite (test_run _ _ _ _ _ _ _ _ _ _ _ Hi). split.
    - intros (v & mid & a & -> & Hstep & Hrest).
      apply Hask in Hstep as [-> ->]. apply Hnext in Hrest as (-> & -> & ->). done.
    - intros (-> & -> & ->). exists r, after, n. split; first done.
      split; [by apply Hask|by apply Hnext].
  Qed.
End Trace.
