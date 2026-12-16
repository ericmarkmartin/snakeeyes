From iris.program_logic Require Import language.
From SnakeEyes.Palladium Require Import Lockstep SequentialRuns Phases.

Definition job_finishes {State R} (j : sequential_job State R) σ r τ :=
  ∃ n, completes_in (job_machine j) n (job_start j) σ r τ.

Section Steps.
  Context {State Label Out : Type}.
  Variable answer : Label -> Type.
  Variable job : ∀ tag, sequential_job State (answer tag).
  Variable next : ∀ tag, answer tag -> Out + Label.
  Local Notation m := (phase_machine answer job next).
  Local Notation start := (phase_start answer job (Out:=Out)).
  Local Notation route := (dispatch_phase answer job).
  Local Notation inner tag := (job_machine (job tag)).
  Local Notation run := (completes_in m).

  Theorem phase_cost tag n σ r τ :
    run n (start tag) σ r τ <->
    ∃ v mid k l, n = k + S l ∧
      completes_in (inner tag) k (job_start (job tag)) σ v mid ∧
      run l (route (next tag v)) mid r τ.
  Proof.
    rewrite /phase_start (completes_bind _ _ _ (phase_context _ _ _ tag)). split.
    - intros (v & mid & k & [|l] & -> & Hrun & Hrest); first by inversion Hrest.
      apply completes_more in Hrest as (q & u & Hstep & Hlast).
      apply (phase_return answer job next) in Hstep as [-> ->]. by exists v,mid,k,l.
    - intros (v & mid & k & l & -> & Hrun & Hlast).
      exists v,mid,k,(S l). split; first done. split; first done.
      apply completes_more. exists (route (next tag v)),mid.
      split; [by apply phase_return|done].
  Qed.

  Definition phase_job tag := Job m (start tag).
  Definition route_result choice σ out τ :=
    match choice with
    | inl r => out = r ∧ τ = σ
    | inr tag => job_finishes (phase_job tag) σ out τ
    end.

  Lemma phase_finishes tag σ out τ :
    job_finishes (phase_job tag) σ out τ <->
    ∃ v mid, job_finishes (job tag) σ v mid ∧ route_result (next tag v) mid out τ.
  Proof.
    split.
    - intros [n Hrun]. apply (phase_cost tag) in Hrun as (v & mid & k & l & _ & Hjob & Hlast).
      exists v,mid. split; first by exists k. unfold route_result.
      destruct (next tag v) as [r|key]; last by exists l.
      by apply (completes_value m) in Hlast as [_ [-> ->]].
    - intros (v & mid & [k Hjob] & Hnext).
      have Hrun : ∃ l, run l (route (next tag v)) mid out τ.
      { unfold route_result in Hnext. destruct (next tag v); last done.
        destruct Hnext as [-> ->]. exists 0. constructor. }
      destruct Hrun as [l Hlast]. exists (k + S l). apply phase_cost. by exists v,mid,k,l.
  Qed.
End Steps.
