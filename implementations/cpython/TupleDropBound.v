From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects LastRoot RootDrain QuietPrefix.
From SnakeEyes.CPython Require Import ReferenceCounts ExactCounts ExactCountUpdate.

Local Open Scope Z_scope.

Section Queue.
  Context `{Countable Id}.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (x : Id) (xs ys : list Id).
  Local Notation value := (exact_value outside fixed).

  (* The check is on the pre-release count, including every temporary
     item. A later decrement cannot make this bound worse. *)
  Definition below_immortal h rs xs :=
    ∀ x, x ∈ xs -> fixed x = false -> value h (pinned rs xs) x < immortal_threshold.

  Lemma prefix_below h rs xs ys :
    below_immortal h rs (xs ++ ys) -> below_immortal h (pinned rs ys) xs.
  Proof.
    intros Hbound x Hx. rewrite -pin_both. apply Hbound. by apply elem_of_app; left.
  Qed.

  Lemma tail_below h rs x xs :
    below_immortal h rs (x :: xs) -> below_immortal h rs xs.
  Proof.
    intros Hbound y Hy Hfixed.
    specialize (Hbound y ltac:(by apply elem_of_cons; right) Hfixed).
    rewrite pin_cons /exact_value /represented_refs Hfixed multiplicity_disj_union in Hbound.
    rewrite /exact_value /represented_refs Hfixed. lia.
  Qed.

  Lemma remaining_positive h rs x :
    last_root h rs x = false -> (0 < represented_refs outside h rs x)%nat.
  Proof.
    intros Hlast. destruct (decide (x ∈ rs)) as [Hx|Hfree].
    - rewrite elem_of_multiplicity in Hx. rewrite /represented_refs. lia.
    - destruct (decide (x ∈ graph_incoming h)) as [Hx|Hnone].
      + rewrite elem_of_multiplicity in Hx. rewrite /represented_refs /external_count. lia.
      + have Hyes : last_root h rs x = true.
        { apply last_root_exact. split; first done.
          intros y d Hd Hedge. apply Hnone, graph_incoming_spec. by exists y,d. }
        congruence.
  Qed.

  Lemma head_shared h rs x xs :
    below_immortal h rs (x :: xs) -> quiet h rs (x :: xs) ->
    shared_after outside fixed h (pinned rs xs) x.
  Proof.
    intros Hbound Hquiet. apply quiet_cons in Hquiet as [Hlast _].
    destruct (fixed x) eqn:Hx; first by left.
    right. split.
    - have Hpos := remaining_positive _ _ _ Hlast. rewrite /exact_value Hx. lia.
    - specialize (Hbound x ltac:(by apply elem_of_cons; left) Hx).
      by rewrite pin_cons (exact_extra _ _ _ _ _ Hx) in Hbound.
  Qed.
End Queue.
