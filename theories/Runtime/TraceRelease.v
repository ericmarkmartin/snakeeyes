From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Modules ImportCache
  AddThenGet CacheProgram CacheProfile CacheBuilder CacheBuilderRun CachePair
  CachePairScene CachePairChecks CacheTraceback.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Runtime.CacheInstallChecks.

Local Notation add := (insertion operations).
Local Notation read := (profile lookups).
Local Notation bytes_name := (input KeyError).
Local Notation temp rs := (rs ⊎ {[+ module_id +]}).

Definition added_state :=
  Scene KeyError (CacheInstallChecks.final (initial KeyError)) [].
Definition waiting :=
  Scene KeyError (installation (final KeyError))
    [read_event; unwind CacheScene.primary].
Definition before_release (rs : gmultiset nat) := (waiting,temp rs).

Lemma obtain rs :
  effect_at (add_bytes add true bytes_name) (start KeyError,rs)
    (Returned module_id) (added_state,temp rs).
Proof.
  have Hrun := bytes_ok operations CachePairScene.initialized decoded bytes_name (start KeyError) rs.
  have Hanswer : bytes operations bytes_name (start KeyError) =
    (Returned module_id, added_state) by vm_compute.
  rewrite Hanswer in Hrun. exact Hrun.
Qed.

Lemma fail_lookup rs :
  effect_at (get_module read key) (added_state,temp rs) (Raised error_id) (before_release rs).
Proof.
  pose proof (current_ok operations key added_state (temp rs)) as Hrun.
  have Hanswer : current operations key added_state = (Raised error_id, waiting)
    by vm_compute.
  rewrite Hanswer in Hrun. exact Hrun.
Qed.

Definition last_release w after :=
  release_value (module_ops add) module_id (Some error_id) w after.

Lemma final_state rs after :
  last_release (before_release rs) after ↔ after = (final KeyError,rs).
Proof.
  change (after = (final KeyError,(temp rs) ∖ {[+ module_id +]}) ↔ after = (final KeyError,rs)).
  have Hrs : (temp rs) ∖ {[+ module_id +]} = rs by multiset_solver.
  by rewrite Hrs.
Qed.

(* The same release witnesses both the client's result and the transfer
   of the last C occurrence into the graph's release protocol. *)
Theorem release_trace rs out after :
  add_then_get add read bytes_name key (start KeyError,rs) out after ↔
  out = Raised error_id ∧ last_release (before_release rs) after.
Proof.
  rewrite (AddThenGet.added _ _ _ _ _ _ _ _ _ (obtain rs)). split.
  - intros (w & Hread & Hdrop). apply (fail_lookup rs) in Hread as [-> ->]. by split.
  - intros [-> Hdrop]. exists (before_release rs).
    split; last done. by apply (fail_lookup rs).
Qed.

(* Ordinary API roots and the pending exception are tracked separately.
   The graph also includes the weak reference owned by the observer. *)
Definition expanded (w : world scene nat) :=
  w.2 ⊎ {[+ error_id +]} ⊎ {[+ observer +]}.

Lemma count_release w after :
  last_release w after -> module_id ∈ expanded w ->
  expanded w = expanded after ⊎ {[+ module_id +]}.
Proof.
  intros ->. rewrite /expanded /released /=.
  have Herr : module_id ≠ error_id by done.
  have Href : module_id ≠ observer by done.
  multiset_solver.
Qed.
