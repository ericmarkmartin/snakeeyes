From Stdlib Require Import ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Indexed.

Section Exchange.
  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable x : O.
  Variable xs : list O.
  Variable i : Z.
  Variable y : O.
  Implicit Types (w after : W) (old : O).

  (* A successful read fixes the selected identity. The intermediate
     state records the replacement before releasing that identity. *)
  Definition exchange : effect W O E := fun w out after =>
    match out with
    | Returned old => at_index xs i = Some old /\
        exists mid, committed model x w (replace_at xs i y) mid /\
          release_item model old mid after
    | Raised e => at_index xs i = None /\ index_failure model OutOfBounds w e after
    end.

  (* Retaining the new value changes only reference ownership.
     Consequently assignment at the same index cannot reject a hit. *)
  Lemma write_after_hit w old status after :
    at_index xs i = Some old -> list_replace model x xs w i y status after ->
    status = Returned tt /\ exchange w (Returned old) after.
  Proof.
    intros Hi Hset. inversion Hset as [prior mid last Hprior Hcommit Hdrop|];
      subst; last congruence.
    have Heq : prior = old by congruence. subst prior.
    split; first done. split; first done. by exists mid.
  Qed.

  Lemma read_error w e after :
    array_read model xs w i (Raised e) after <-> exchange w (Raised e) after.
  Proof.
    split; first by intros Hread; inversion Hread; subst.
    intros [Hi Hfail]. by apply ReadMiss.
  Qed.

  Lemma read_success w old after :
    array_read model xs w i (Returned old) after <-> at_index xs i = Some old /\ after = w.
  Proof.
    split; first by intros Hread; inversion Hread; subst.
    intros [Hi ->]. by apply ReadHit.
  Qed.

  Lemma visible_before_release w old after :
    exchange w (Returned old) after ->
    exists mid, contents model ListPayload mid x = Some (replace_at xs i y) /\
      at_index (replace_at xs i y) i = Some y /\ release_item model old mid after.
  Proof.
    intros [Hi (mid & [_ Hrow] & Hrelease)]. exists mid.
    split; first done. split; last done. exact (replacement_visible xs i old y Hi).
  Qed.

  Lemma deferred w old after :
    (forall mid, release_item model old mid after -> after = mid) ->
    exchange w (Returned old) after ->
    contents model ListPayload after x = Some (replace_at xs i y).
  Proof.
    intros Hdrop Hrun.
    destruct (visible_before_release w old after Hrun) as (mid & Hrow & _ & Hrelease).
    by rewrite (Hdrop mid Hrelease).
  Qed.
End Exchange.
