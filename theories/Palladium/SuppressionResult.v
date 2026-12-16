From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager.
From SnakeEyes.Palladium Require Import PhaseRuns ManagerStack ManagerStackRuns
  AfterSuppression GetterHeap ManagerHeap ManagerMethod ManagerMethodSafety ManagerOutcome.

Definition blocks_result {A E} (first second : api_result (completion A) E) :=
  match first with
  | Returned Suppressed => (true,second)
  | _ => (false,first)
  end.

Lemma blocks_at {W A E} (left right : effect W (completion A) E) w first mid second final :
  effect_at left w first mid ->
  (first = Returned Suppressed -> effect_at right mid second final) ->
  ∀ r u, suppression_trace left right w r u <-> r = blocks_result first second ∧ u = (if r.1 then final else mid).
Proof.
  intros Hl Hr [more r] u. unfold suppression_trace. destruct more; cbn [fst snd].
  - split.
    + intros (v & H1 & H2). apply Hl in H1 as [<- ->].
      apply (Hr eq_refl) in H2 as [-> ->]. done.
    + destruct first as [[a|]|e]; try by intros [H _]; discriminate.
      intros [[= ->] ->]. exists mid. split; [by apply Hl|by apply (Hr eq_refl)].
  - rewrite Hl. by destruct first as [[a|]|e]; cbn [blocks_result]; naive_solver.
Qed.

Definition two_activations c := after_suppression (with_methods c 2) (with_methods c 2).
Definition twice_result c := blocks_result (first_outcome c) (later_outcome c).
Local Notation start := (Installed false).
Local Notation action c := (with_context
  (stack_context (manager_program_at c) outer_scope (manager_config c))
  (stack_block (manager_program_at c) outer_scope 7) 2).

Theorem twice_effect c r u :
  suppression_trace (action c) (action c) start r u <->
  r = twice_result c ∧ u = Replaced.
Proof.
  rewrite (blocks_at _ _ _ _ _ _ Replaced (first_manager c) (λ _, later_manager c)).
  by destruct r as [[] r].
Qed.

Theorem twice_exact c r σ :
  job_finishes (two_activations c) (start,None) r σ <->
  r = twice_result c ∧ σ = (Replaced,pending r.2).
Proof.
  have Hjob := stack_manager_exact (manager_program_at c) outer_scope (manager_config c) 7 2.
  rewrite (after_suppression_effect (action c) (action c) _ _ _ (Hjob start) Hjob r σ).
  setoid_rewrite (twice_effect c). naive_solver.
Qed.

(* Only a suppressing first exit can reach the second manager. The
   new lookup then selects the non-callable replacement. *)
Example suppression_reaches_changed_exit :
  job_finishes (two_activations ExitSuppresses) (start,None) (true,Raised 17)
    (Replaced,Some 17).
Proof. by apply twice_exact. Qed.

Example returns_skip_reentry :
  job_finishes (two_activations BodyReturns) (start,None)
    (false,Returned (Completed 2)) (Replaced,None).
Proof. by apply twice_exact. Qed.
