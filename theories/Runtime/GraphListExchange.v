From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed ListExchange
  SequenceStorage SequenceProducts GraphTuple GraphCollection GraphCollectionAPI GraphIndex
  GraphList GraphListEdit.

Section Lists.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Local Notation table := (storage cfg).
  Local Notation ops := (operations cfg).
  Implicit Types (w mid after : queue_state Id) (x old y : Id) (h : sequence_header Id)
    (xs ys : list Id) (i : Z).

  Lemma queue_equal w after :
    same_queue w after -> graph after = graph w -> after = w.
  Proof. destruct w,after; rewrite /same_queue /=. by intros [-> [-> ->]] ->. Qed.

  Lemma exact_commit w x h xs ys mid :
    row w x h xs ->
    Indexed.committed table x w ys mid <->
    items_live (graph w) ys /\ mid = edit w x h ys.
  Proof.
    intros Hrow. split.
    - intros [[Hqueue (hdr & vs & Hprev & Hlive & Hgraph)] _].
      rewrite /row in Hrow. rewrite Hrow in Hprev. injection Hprev as <- <-.
      split; first done. exact (queue_equal (edit w x h ys) mid Hqueue Hgraph).
    - intros [Hlive ->]. by apply (commit cfg _ _ _ xs).
  Qed.

  (* Recover the exact graph at the boundary where the displaced
     reference is released, leaving the release effect unrestricted. *)
  Lemma exact_hit w x h xs i y old after :
    row w x h xs ->
    exchange table x xs i y w (Returned old) after <->
      at_index xs i = Some old /\ items_live (graph w) (replace_at xs i y) /\
      release_item table old (edit w x h (replace_at xs i y)) after.
  Proof.
    intros Hrow. split.
    - intros [Hi (mid & Hcommit & Hrelease)].
      apply (exact_commit _ _ _ _ _ _ Hrow) in Hcommit as [Hlive ->]. auto.
    - intros [Hi [Hlive Hrelease]]. split; first done.
      exists (edit w x h (replace_at xs i y)). split; last done.
      by apply (exact_commit _ _ _ _ _ _ Hrow).
  Qed.

  Variable profile : edit_profile cfg.
  Local Notation exc := (index_id (missing profile)).

  Definition reply w x h xs i y : api_result Id Id * queue_state Id :=
    match at_index xs i with
    | Some old => (Returned old,edit w x h (replace_at xs i y))
    | None => (Raised exc,w)
    end.

  Lemma reply_correct w x h xs i y :
    row w x h xs -> items_live (graph w) xs -> live (heap w) y ->
    let r := reply w x h xs i y in exchange table x xs i y w r.1 r.2.
  Proof.
    intros Hrow Hlive Hy. rewrite /reply. destruct (at_index xs i) as [old|] eqn:Hi.
    - apply (exact_hit _ _ _ _ _ _ _ _ Hrow). split; first done.
      split; first exact (replacement_live _ _ _ _ Hlive Hy).
      split; first done. exact (GraphListEdit.deferred profile _ _).
    - split; first done. by apply (failure_exact cfg (missing profile)).
  Qed.

  Lemma reply_unique w x h xs i y out after :
    row w x h xs ->
    (forall old g g', on_item_release ops old g g' -> g' = g) ->
    exchange table x xs i y w out after -> (out,after) = reply w x h xs i y.
  Proof.
    intros Hrow Hdefer. destruct out as [old|e].
    - rewrite (exact_hit _ _ _ _ _ _ _ _ Hrow).
      intros [Hi [_ [Hqueue Hrelease]]].
      rewrite /reply Hi. f_equal. eapply queue_equal; first exact Hqueue.
      exact (Hdefer _ _ _ Hrelease).
    - intros [Hi Hfailure].
      apply (failure_exact cfg (missing profile)) in Hfailure as [-> ->]. by rewrite /reply Hi.
  Qed.
End Lists.
