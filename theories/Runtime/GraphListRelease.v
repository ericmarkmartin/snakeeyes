From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage GraphCollection
  GraphCollectionAPI GraphIndex GraphList GraphListEdit GraphListExchange.

Section Release.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Local Notation table := (storage cfg).
  Implicit Types (w after : queue_state Id) (x y : Id) (h : sequence_header Id)
    (xs : list Id) (i : Z).

  (* Capture the root to be dropped. A hit transfers the incoming
     root to the list and displaces an edge. On a miss the uninstalled
     incoming root is itself the disposable one. *)
  Definition detached xs i y :=
    match at_index xs i with
    | Some old => (true,old)
    | None => (false,y)
    end.

  Definition before_drop w x h xs i y :=
    match at_index xs i with
    | Some _ => edit w x h (replace_at xs i y)
    | None => w
    end.

  Definition status (ok : bool) : api_result unit Id :=
    if ok then Returned tt else Raised (index_id reserve).

  Lemma hit_visible w x h xs i y old :
    at_index xs i = Some old ->
    let mid := before_drop w x h xs i y in
    detached xs i y = (true,old) /\
      contents table ListPayload mid x = Some (replace_at xs i y) /\
      at_index (replace_at xs i y) i = Some y.
  Proof.
    intros Hi. rewrite /before_drop /detached Hi. split; first done. split.
    - apply edited_contents.
    - by eapply replacement_visible.
  Qed.

  Lemma rejected w x h xs i y :
    at_index xs i = None ->
    detached xs i y = (false,y) /\ before_drop w x h xs i y = w.
  Proof. intros Hi. by rewrite /detached /before_drop Hi. Qed.

  (* Index failure is installed in the world that the callback returns.
     Neither branch is allowed to restore a stale pre-callback world. *)
  Lemma staged w x h xs i y out after :
    row w x h xs -> items_live (graph w) xs -> live (heap w) y ->
    list_replace table x xs w i y out after <->
      out = status (detached xs i y).1 /\
      release_item table (detached xs i y).2 (before_drop w x h xs i y) after.
  Proof.
    intros Hrow Hlive Hy. split.
    - intros Hstep. inversion Hstep as [old mid last Hi Hcommit Hrelease|
        mid e last Hi Hrelease Hfail]; subst.
      + apply (exact_commit cfg _ _ _ _ _ _ Hrow) in Hcommit as [_ ->].
        by rewrite /detached /before_drop Hi.
      + apply (failure_exact cfg reserve) in Hfail as [-> ->].
        by rewrite /detached /before_drop Hi.
    - rewrite /detached /before_drop. destruct (at_index xs i) as [old|] eqn:Hi;
        intros [-> Hrelease].
      + eapply Replaced; [exact Hi| |exact Hrelease].
        exact (GraphList.commit cfg w x h xs _ Hrow (replacement_live _ _ _ _ Hlive Hy)).
      + eapply Invalid; [exact Hi|exact Hrelease|]. by apply (failure_exact cfg reserve).
  Qed.

End Release.

(* Deferring all releases recovers the original edit worker for both
   valid and invalid indices. *)
Lemma deferred_execution {Id : Type} `{Countable Id} (cfg : collection_config Id)
    (profile : edit_profile cfg) w x h xs i y :
  GraphListEdit.execute cfg profile w x h xs (Replace i y) =
    (status cfg (missing profile) (detached xs i y).1,before_drop w x h xs i y).
Proof.
  rewrite /GraphListEdit.execute /detached /before_drop.
  by destruct (at_index xs i).
Qed.
