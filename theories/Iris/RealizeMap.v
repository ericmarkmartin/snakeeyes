From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BuildMap.
From SnakeEyes.Iris Require Import Bind BuildJob BuildDrain BuildMap
  Realization RealizeBind RealizeBuild.

Section Dictionary.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable svc : services Σ O E.
  Variable impl : dict_entries Σ O E.
  Local Notation task := (job Σ W O E).
  Definition realizable_dict :=
    realizable (new impl) ∧ realizable (set impl) ∧ realizable (report impl).

  Lemma realize_fail (more : list task) live err :
    realizable_services svc -> realizable_jobs more ->
    realizable (fail_code svc more live err).
  Proof.
    intros Hsvc Hmore. apply realize_invoke; first by apply realize_discard.
    intros e. apply realize_invoke; first by apply realize_release; destruct Hsvc as (_ & _ & _ & H).
    intros []. apply realize_finish.
  Qed.

  Lemma realize_entries (ps : list (task * task)) d :
    realizable_services svc -> realizable_dict -> realizable_jobs (units ps) ->
    realizable (entries_code svc impl ps d).
  Proof.
    intros Hsvc (_ & Hset & _).
    have Hd := proj2 (proj2 (proj2 Hsvc)).
    induction ps as [|[key value] ps IH]; first by intros; apply realize_finish.
    intros Hjobs. apply Forall_cons in Hjobs as [Hk Hrest].
    destruct (proj1 (Forall_cons _ _ _) Hrest) as [Hv Hmore].
    rewrite /entries_code /= units_map. apply realize_invoke; first exact Hk.
    intros [k|e]; last exact (realize_fail (value :: units ps) [d] e Hsvc Hrest).
    apply realize_invoke; first exact Hv. intros [v|e]; last exact (realize_fail (units ps) [k;d] e Hsvc Hmore).
    apply realize_invoke; first done. intros [[]|e]; last exact (realize_fail (units ps) [k;v;d] e Hsvc Hmore).
    apply realize_invoke; first done. intros [].
    apply realize_invoke; first done. intros []. by apply IH.
  Qed.

  Theorem realize_dictionary (jobs : list task) :
    realizable_services svc -> realizable_dict -> realizable_jobs jobs ->
    realizable (dict_code svc impl jobs).
  Proof.
    intros Hsvc Hdict Hjobs. rewrite /dict_code /dict_ops pairs_map.
    destruct (pairs jobs) as [ps|] eqn:Hp.
    - apply realize_invoke; first exact (proj1 Hdict).
      intros [d|e]; last exact (realize_fail jobs [] e Hsvc Hjobs).
      apply (realize_entries ps d); try done. by rewrite (units_pairs _ _ Hp).
    - apply realize_invoke; first exact (proj2 (proj2 Hdict)).
      intros e. exact (realize_fail jobs [] e Hsvc Hjobs).
  Qed.
End Dictionary.
