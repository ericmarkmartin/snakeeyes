From Stdlib Require Import ssreflect List Bool.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects LastRoot RootDrain.
Import ListNotations.

Section Prefix.
  Context `{Countable Id}.
  Implicit Types (h k : object_heap Id) (rs : gmultiset Id)
    (x y : Id) (xs ys rest : list Id).

  Lemma pinned_last h rs x xs :
    last_root h (pinned rs xs) x = true ↔ last_root h rs x = true ∧ x ∉ xs.
  Proof.
    rewrite !last_root_exact /unheld /pinned gmultiset_elem_of_disj_union
      elem_of_list_to_set_disj. tauto.
  Qed.

  (* Every occurrence can be dropped without invoking a last-release
     handler exactly when every identity has independent protection.
     A duplicate helps until the final copy is removed. *)
  Definition quiet h rs xs := Forall (λ x,last_root h rs x = false) xs.

  Lemma quiet_cons h rs x xs :
    quiet h rs (x :: xs) ↔ last_root h (pinned rs xs) x = false ∧ quiet h rs xs.
  Proof.
    rewrite /quiet Forall_cons_iff. split.
    - intros [Hx Hxs]. split; last done.
      apply not_true_is_false. rewrite pinned_last Hx. by intros [Hfalse _].
    - intros [Hx Hxs]. split; last done.
      destruct (decide (x ∈ xs)) as [Hin|Hout].
      + by rewrite Forall_forall in Hxs; apply Hxs.
      + apply not_true_is_false. intros Hyes.
        have Hy : last_root h (pinned rs xs) x = true by apply pinned_last.
        by rewrite Hx in Hy.
  Qed.

  Definition skip rs x h k := last_root h rs x = false ∧ k = h.

  Lemma quiet_exact h rs xs k :
    drops skip rs xs h k ↔ quiet h rs xs ∧ k = h.
  Proof.
    induction xs as [|x xs IH]; first by simpl; split; [intros; split; first constructor|intros []].
    simpl. rewrite quiet_cons. split.
    - intros (m & [Hx ->] & Hrest). by apply IH in Hrest as [Hxs ->].
    - intros [[Hx Hxs] ->]. exists h. split; [by split|by apply IH].
  Qed.

  (* Stop at the first last release. Any suffix must be checked against
     the graph returned by that callback. *)
  Fixpoint first h rs xs : option (list Id * Id * list Id) :=
    match xs with
    | [] => None
    | x :: rest =>
        if last_root h (pinned rs rest) x then Some ([],x,rest)
        else option_map (λ '(pre,y,tail),(x :: pre,y,tail)) (first h rs rest)
    end.

  Lemma first_none h rs xs :
    first h rs xs = None ↔ quiet h rs xs.
  Proof.
    induction xs as [|x xs IH]; first by split; [intros; constructor|].
    simpl. rewrite quiet_cons -IH.
    destruct (last_root h (pinned rs xs) x), (first h rs xs); naive_solver.
  Qed.

  Lemma first_exact h rs xs ys x rest :
    first h rs xs = Some (ys,x,rest) ↔
      xs = ys ++ x :: rest ∧ quiet h (pinned rs (x :: rest)) ys ∧
      last_root h (pinned rs rest) x = true.
  Proof.
    split.
    - revert ys. induction xs as [|a xs IH]; intros ys; first done.
      simpl. destruct (last_root h (pinned rs xs) a) eqn:Ha.
      + intros [= <- <- <-]. split; first done. split; first constructor. done.
      + destruct (first h rs xs) as [[[pre y] tail]|] eqn:Hfirst; last done.
        intros [= <- <- <-]. destruct (IH pre eq_refl) as (-> & Hpre & Hx).
        split; first done. split; last done. rewrite quiet_cons -pin_both. done.
    - intros (-> & Hy & Hx). induction ys as [|a ys IH].
      + simpl. by rewrite Hx.
      + apply quiet_cons in Hy as [Ha Hys]. rewrite -pin_both in Ha.
        simpl. by rewrite Ha (IH Hys).
  Qed.
End Prefix.
