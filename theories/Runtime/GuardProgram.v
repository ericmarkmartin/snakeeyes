From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram OnError.

Section Guard.
  Context {W A O E : Type}.
  Variable release : O -> option E -> W -> W.
  Variable x : O.
  Variable f : program W A E.

  (* On success the caller still owns the temporary. On failure its
     release observes the pending exception and the updated state. *)
  Definition guard : program W A E := λ s,
    match f s with
    | (Raised e,mid) => (Raised e,release x (Some e) mid)
    | success => success
    end.

  Lemma guard_ok step :
    implements step f ->
    implements (on_error (released release) x step) guard.
  Proof.
    intros Hstep s out after. specialize (Hstep s).
    unfold guard. destruct (f s) as [[v|e] mid]; simpl in Hstep;
      destruct out as [y|err].
    - apply Hstep.
    - rewrite release_failure /cleanup. split.
      + intros (u & Hrun & _). apply Hstep in Hrun as [Hbad _]. discriminate.
      + intros [Hbad _]. discriminate.
    - rewrite keep_success Hstep. split; intros [Hbad _]; discriminate.
    - rewrite release_failure /cleanup. split.
      + intros (u & Hrun & Hd). apply Hstep in Hrun as [[= ->] ->]. done.
      + intros [[= ->] ->]. exists mid. split; [by apply Hstep|done].
  Qed.

  Lemma guard_refine drop step :
    (∀ err s after,drop x err s after ↔ after = release x err s) ->
    implements step f -> implements (on_error drop x step) guard.
  Proof.
    intros Hd Hstep s out after. rewrite -(guard_ok _ Hstep s out after).
    destruct out; first done. rewrite !release_failure /cleanup.
    f_equiv. intros u. by rewrite Hd.
  Qed.
End Guard.
