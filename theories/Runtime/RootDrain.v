From Stdlib Require Import List ssreflect.
From stdpp Require Import gmultiset list.
From SnakeEyes.Runtime Require Import OnError.

(* The multiset argument to a callback omits the current temporary
   root. Every later occurrence is still held, including duplicates. *)
Section Drain.
  Context `{Countable Id} {W : Type}.
  Implicit Types (xs ys : list Id) (rs : gmultiset Id) (w after : W).

  Definition pinned rs xs := rs ⊎ list_to_set_disj xs.
  Lemma pin_empty rs : pinned rs [] = rs.
  Proof. by rewrite /pinned list_to_set_disj_nil right_id_L. Qed.
  Lemma pin_cons rs x xs : pinned rs (x :: xs) = pinned rs xs ⊎ {[+ x +]}.
  Proof. rewrite /pinned list_to_set_disj_cons. multiset_solver. Qed.
  Lemma pin_both rs xs ys : pinned rs (xs ++ ys) = pinned (pinned rs ys) xs.
  Proof. rewrite /pinned list_to_set_disj_app. multiset_solver. Qed.

  Variable R : gmultiset Id -> Id -> W -> W -> Prop.

  Fixpoint drops rs xs w after : Prop :=
    match xs with
    | [] => after = w
    | x :: rest => exists mid, R (pinned rs rest) x w mid /\ drops rs rest mid after
    end.

  Lemma drops_app rs xs ys w after :
    drops rs (xs ++ ys) w after <->
    exists mid, drops (pinned rs ys) xs w mid /\ drops rs ys mid after.
  Proof.
    revert w. induction xs as [|x xs IH]; intros w.
    - simpl. split; [by exists w|by intros (mid & -> & Htail)].
    - simpl. rewrite pin_both. split.
      + intros (a & Hx & Hrest). apply IH in Hrest as (b & Hxs & Hys).
        exists b. split; last done. by exists a.
      + intros (b & (a & Hx & Hxs) & Hys). exists a. split; first done.
        apply IH. by exists b.
  Qed.

  Lemma forget {E} (release : Id -> option E -> W -> W -> Prop) err rs xs w after :
    (forall keep x a b, R keep x a b -> release x err a b) ->
    drops rs xs w after -> release_all release xs err w after.
  Proof.
    intros Hadmit. revert w. induction xs as [|x xs IH]; first done.
    intros w (mid & Hx & Hrest). exists mid. split; [by eapply Hadmit|by apply IH].
  Qed.

  Variable step : gmultiset Id -> Id -> W -> W.

  Fixpoint execute rs xs w :=
    match xs with
    | [] => w
    | x :: rest => execute rs rest (step (pinned rs rest) x w)
    end.

  Lemma exact rs xs w after :
    (forall keep x a b, R keep x a b <-> b = step keep x a) ->
    drops rs xs w after <-> after = execute rs xs w.
  Proof.
    intros Hstep. revert w. induction xs as [|x xs IH]; intros w; first done.
    simpl. split.
    - intros (mid & Hx & Hrest). apply Hstep in Hx. subst mid. by apply IH.
    - intros Heq. exists (step (pinned rs xs) x w). split; [by apply Hstep|by apply IH].
  Qed.

  Lemma execute_app rs xs ys w :
    execute rs (xs ++ ys) w = execute rs ys (execute (pinned rs ys) xs w).
  Proof.
    revert w. induction xs as [|x xs IH]; intros w; first done.
    simpl. by rewrite pin_both IH.
  Qed.
End Drain.
