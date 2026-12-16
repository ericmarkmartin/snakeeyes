From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Palladium Require Import Phases PhaseRuns ManagerJobs StatementProjection.

(* Compare completed runs of two checked programs through the
   relation used in their contracts. The indicator is observable.
   Private resources and native environments stay with the binding. *)
Section Comparison.
  Context {V W E R : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable public : sequential_job (W * option E) R.
  Variable concrete : sequential_job (V * option E) R.
  Variable action : W -> R -> W -> Prop.
  Variable actual : V -> R -> V -> Prop.
  Variable indicator : R -> option E.
  Variable v : V.
  Variable prior : option E.

  Hypothesis Hpublic : job_effect public (view v) prior (action (view v)) indicator.
  Hypothesis Hconcrete : job_effect concrete v prior (actual v) indicator.
  Hypothesis Hprojects : projects_answer view valid action actual.
  Hypothesis Hv : valid v.

  Theorem project_completion r u err :
    job_finishes concrete (v,prior) r (u,err) ->
    job_finishes public (view v,prior) r (view u,err) ∧ valid u.
  Proof.
    intros Hrun. apply Hconcrete in Hrun as (z & Hstep & [= <- ->]).
    destruct (Hprojects _ _ _ Hv Hstep) as [Habstract Hvalid].
    split; last done. apply Hpublic. by exists (view u).
  Qed.

  (* If the public result and world are unique, one concrete
     witness suffices for the converse. It can carry additional
     facts such as the precise sequence of calls. Neither the
     projection nor determinacy alone entails termination. *)
  Theorem compare_completions (witness : V -> Prop) :
    (∀ r w a z, action (view v) r w -> action (view v) a z -> r = a ∧ w = z) ->
    (∃ a u, actual v a u ∧ witness u) ->
    ∀ r w err, job_finishes public (view v,prior) r (w,err) <->
      ∃ u, job_finishes concrete (v,prior) r (u,err) ∧ view u = w ∧ valid u ∧ witness u.
  Proof.
    intros Hunique (a & t & Hstep & Hpost) r w err. split.
    - intros Hrun. apply Hpublic in Hrun as (z & Hspec & [= <- ->]).
      destruct (Hprojects _ _ _ Hv Hstep) as [Habstract Hvalid].
      destruct (Hunique _ _ _ _ Hspec Habstract) as [-> ->].
      exists t. split; last by repeat split. apply Hconcrete. by exists t.
    - intros (u & Hrun & <- & _). exact (proj1 (project_completion _ _ _ Hrun)).
  Qed.
End Comparison.
