From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Bind BuildJob BuildDrain BuildGroup Realization RealizeBind ReleaseRealization.

Section Realize.
  Context {Σ : gFunctors} {W O E R : Type}.
  Variable svc : services Σ O E.
  Variable impl : entries Σ O E R.
  Local Notation task := (job Σ W O E).
  Definition realizable_jobs (jobs : list task) := Forall (λ j, realizable (code j)) jobs.
  Definition realizable_services :=
    realizable (reserve svc) ∧ realizable (take_error svc) ∧
    realizable (put_error svc) ∧ realizable (drop svc).
  Definition realizable_storage :=
    realizable (new impl) ∧ realizable (push impl) ∧
    realizable (publish impl) ∧ realizable (abandon impl).

  Lemma realize_release held :
    realizable (drop svc) -> realizable (release_all svc held).
  Proof.
    intros Hd. apply realize_invoke; first by apply realize_drain.
    intros []. apply realize_finish.
  Qed.

  Lemma realize_walk jobs keep held :
    realizable_services -> realizable_jobs jobs ->
    realizable (walk_code svc jobs keep held).
  Proof.
    intros (_ & Htake & Hput & Hdrop) Hjobs. revert keep held.
    induction Hjobs as [|j more Hj Hmore IH]; intros keep held; first by apply realize_release.
    simpl. apply realize_invoke; first done. intros saved.
    apply realize_invoke; first done. intros out.
    apply realize_invoke; first done. intros []. destruct out as [x|e]; last apply IH.
    destruct keep; first apply IH. apply realize_invoke; first done. intros []. apply IH.
  Qed.

  Lemma realize_discard jobs e :
    realizable_services -> realizable_jobs jobs ->
    realizable (discard_code svc jobs e).
  Proof.
    intros Hsvc Hjobs. apply realize_invoke; first exact (proj1 Hsvc).
    intros fault. apply realize_invoke; first by apply realize_walk.
    intros []. apply realize_finish.
  Qed.

  Lemma realize_fill jobs r :
    realizable_services -> realizable_storage -> realizable_jobs jobs ->
    realizable (fill_code svc impl jobs r).
  Proof.
    intros Hsvc (_ & Hpush & Hpub & Habort) Hjobs. revert r.
    induction Hjobs as [|j more Hj Hmore IH]; intros r; simpl.
    - apply realize_invoke; first done. intros x. apply realize_finish.
    - apply realize_invoke; first done. intros [x|e].
      + apply realize_invoke; first done. exact IH.
      + apply realize_invoke; first by apply realize_discard.
        intros err. apply realize_invoke; first done. intros []. apply realize_finish.
  Qed.

  Theorem realize_group jobs :
    realizable_services -> realizable_storage -> realizable_jobs jobs ->
    realizable (group_code svc impl jobs).
  Proof.
    intros Hsvc Hstore Hjobs. apply realize_invoke; first exact (proj1 Hstore).
    intros [r|e]; first by apply realize_fill.
    apply realize_invoke; first by apply realize_discard. intros err. apply realize_finish.
  Qed.
End Realize.
