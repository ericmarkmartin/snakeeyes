From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace TemporaryKey Sequence FastInput.

(* Both calls borrow the same key. The second borrows the returned
   object and cleanup consumes the first call's owned occurrence. *)
Definition keyed_temporary {W I O K E}
    (first : I -> K -> effect W O E) (next : O -> K -> effect W O E)
    (release : O -> option E -> W -> W -> Prop) x k :=
  temporary_key (fun input => first input k) next release x k.

Section Stable.
  Context {W I O K E : Type}.
  Variable first : I -> K -> effect W O E.
  Variable next : O -> K -> effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable x : I.
  Variable k : K.
  Variable w : W.

  Definition stable := forall y mid,
    first x k w (Returned y) mid -> effect_at (next y k) mid (Returned y) mid.

  Lemma repeated out after :
    stable ->
    keyed_temporary first next release x k w out after <->
    match out with
    | Returned y => exists mid, first x k w (Returned y) mid /\ release y None mid after
    | Raised e => first x k w (Raised e) after
    end.
  Proof.
    intros Hstable. destruct out as [y|e].
    - rewrite /keyed_temporary /temporary_key chain_returned. split.
      + intros (raw & mid & Hfirst & last & Hnext & Hd).
        apply (Hstable _ _ Hfirst) in Hnext as [[= ->] ->]. by exists mid.
      + intros (mid & Hfirst & Hd). exists y,mid. split; first done.
        exists mid. split; [by apply (Hstable _ _ Hfirst)|done].
    - rewrite /keyed_temporary failed_at. split; last by left.
      intros [H|(raw & mid & last & Hfirst & Hnext & _)]; first done.
      apply (Hstable _ _ Hfirst) in Hnext as [Hbad _]. discriminate.
  Qed.

  Lemma inert out after :
    stable -> (forall y mid last, first x k w (Returned y) mid ->
      (release y None mid last <-> last = mid)) ->
    keyed_temporary first next release x k w out after <-> first x k w out after.
  Proof.
    intros Hstable Hdrop. rewrite (repeated _ _ Hstable). destruct out as [y|e]; last done.
    split.
    - intros (mid & Hfirst & Hd). by apply (Hdrop y mid after Hfirst) in Hd as ->.
    - intros Hfirst. exists after. split; first done. by apply (Hdrop _ _ _ Hfirst).
  Qed.
End Stable.

Section Fast.
  Context {W O E : Type}.
  Variable ops : sequence_ops W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Definition twice := keyed_temporary (fast ops) (fast ops) release.

  Lemma fast_result x msg w y mid :
    fast ops x msg w (Returned y) mid -> fast_input ops mid y = true.
  Proof.
    rewrite /fast. destruct (fast_input ops w x) eqn:Hfast.
    - by intros [[= ->] ->].
    - intros Hrun. apply split_slow in Hrun as [_ Hlist].
      by rewrite /fast_input Hlist.
  Qed.

  Lemma fast_stable x msg w : stable (fast ops) (fast ops) x msg w.
  Proof.
    intros y mid Hrun r last. by rewrite /fast (fast_result _ _ _ _ _ Hrun).
  Qed.

  Lemma fast_twice x msg w out after :
    twice x msg w out after <->
    match out with
    | Returned y => exists mid, fast ops x msg w (Returned y) mid /\ release y None mid after
    | Raised e => fast ops x msg w (Raised e) after
    end.
  Proof. exact (repeated _ _ _ _ _ _ out after (fast_stable x msg w)). Qed.

  Lemma fast_inert x msg w out after :
    (forall y mid last, fast_input ops mid y = true -> (release y None mid last <-> last = mid)) ->
    twice x msg w out after <-> fast ops x msg w out after.
  Proof.
    intros Hdrop. apply inert; first apply fast_stable.
    intros y mid last Hrun. exact (Hdrop _ _ _ (fast_result _ _ _ _ _ Hrun)).
  Qed.

  Lemma twice_at x msg w out mid after :
    effect_at (fast ops x msg) w out mid ->
    (match out with
    | Returned y => forall last, release y None mid last <-> last = after
    | Raised _ => after = mid
    end) -> effect_at (twice x msg) w out after.
  Proof.
    intros Hfirst Hrelease. destruct out as [y|e].
    - eapply chain_success_at; first exact Hfirst.
      eapply cleanup_at; last exact Hrelease.
      exact (fast_stable x msg w y mid (proj2 (Hfirst _ _) (conj eq_refl eq_refl))).
    - subst after. by eapply chain_error_at.
  Qed.
End Fast.
