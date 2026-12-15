From Stdlib Require Import Bool List ZArith ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage SequenceProducts
  GraphCollection GraphCollectionAPI GraphList GraphListEdit LastRoot.
Import ListNotations.

(* A finalizer observes a known list and appends a copy of its first
   item. Allocation failure is handled inside the finalizer. This
   effect describes what a client can assume without root counts. *)
Section Finalizer.
  Context `{Countable Id}.
  Variable watched target : Id.
  Implicit Types (g : sequence_world Id) (w : queue_state Id) (rs : gmultiset Id)
    (x y : Id) (h : sequence_header Id) (xs : list Id).

  Definition repeated y xs := (y :: xs) ++ [y].

  Definition allowed x g after :=
    after = g \/
      x = watched /\ exists h y xs,
        payloads g !! target = Some (h,Published ListPayload (y :: xs)) /\
        after = put_payload g target h (Published ListPayload (repeated y xs)).

  Definition outstanding w rs :=
    (rs ⊎ list_to_set_disj (retained w)) ⊎ list_to_set_disj (waiting w).

  Definition enabled w rs x :=
    bool_decide (x = watched /\ target ∈ rs) && last_root (heap w) (outstanding w rs) x.

  Definition observe w rs x :=
    if enabled w rs x then
      match payloads (graph w) !! target with
      | Some (h,Published ListPayload (y :: xs)) => Some (h,y,xs)
      | _ => None
      end
    else None.

  Lemma observed w rs x h y xs :
    observe w rs x = Some (h,y,xs) <->
      x = watched /\ target ∈ rs /\ unheld (heap w) (outstanding w rs) x /\
      row w target h (y :: xs).
  Proof.
    have Hiff : enabled w rs x = true <->
      (x = watched /\ target ∈ rs) /\ unheld (heap w) (outstanding w rs) x
      by rewrite /enabled andb_true_iff bool_decide_eq_true last_root_exact.
    split.
    - rewrite /observe. destruct (enabled w rs x) eqn:He; last discriminate.
      destruct (proj1 Hiff eq_refl) as [[-> Htarget] Hfree].
      destruct (payloads (graph w) !! target) as [[hdr phase]|] eqn:Hrow; last discriminate.
      destruct phase as [k slots|[] [|z vs]]; try discriminate.
      intros [= <- <- <-]. by split; [done|split; [done|split]].
    - intros (Hx & Htarget & Hfree & Hrow).
      have He : enabled w rs x = true by apply Hiff.
      rewrite /row in Hrow. by rewrite /observe He Hrow.
  Qed.

  Lemma held w rs x :
    x ∈ outstanding w rs -> observe w rs x = None.
  Proof.
    intros Hin. destruct (observe w rs x) as [[[h y] xs]|] eqn:He; last done.
    by apply observed in He as (_ & _ & [Hno _] & _).
  Qed.

  Lemma referenced w rs x y d :
    object_at (heap w) y d -> strong_edge d x -> observe w rs x = None.
  Proof.
    intros Hd Hedge. by rewrite /observe /enabled (edge_keeps_live _ _ _ _ _ Hd Hedge) andb_false_r.
  Qed.

  Lemma no_new_edges h y xs x :
    strong_edge (sequence_record h (Published ListPayload (repeated y xs))) x <->
      strong_edge (sequence_record h (Published ListPayload (y :: xs))) x.
  Proof.
    rewrite !sequence_edge /phase_slots /repeated fmap_app elem_of_app.
    rewrite /= !elem_of_cons elem_of_nil. tauto.
  Qed.

  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Local Notation accept w xs := (admit_size profile w target (S (length xs))).

  Definition callback w h y xs :=
    if accept w (y :: xs) then edit w target h (repeated y xs) else w.

  Definition result w rs x :=
    match observe w rs x with
    | None => w
    | Some (h,y,xs) => callback w h y xs
    end.

  Lemma action w rs x :
    same_queue w (result w rs x) /\ allowed x (graph w) (graph (result w rs x)).
  Proof.
    rewrite /result. destruct (observe w rs x) as [[[h y] xs]|] eqn:He;
      last by split; [done|left].
    apply observed in He as (-> & _ & _ & Hrow).
    rewrite /callback. destruct (accept w (y :: xs)); split; try done.
    - right. split; first done. by exists h,y,xs.
    - by left.
  Qed.

  (* Duplicating an existing edge cannot make the watched object
     reachable again. This still holds when growth fails. *)
  Lemma not_resurrected w rs x :
    consistent (graph w) -> unheld (heap w) (outstanding w rs) x ->
    unheld (heap (result w rs x)) (outstanding (result w rs x) rs) x.
  Proof.
    intros Hok [Hfree Hno]. rewrite /result.
    destruct (observe w rs x) as [[[h y] xs]|] eqn:He; last done.
    apply observed in He as (_ & _ & _ & Hrow).
    rewrite /callback. destruct (accept w (y :: xs)); last done.
    split; first done. intros z d Hd.
    rewrite /object_at /heap /edit /put_payload /= in Hd.
    destruct (decide (target = z)) as [<-|Hne].
    - rewrite lookup_insert_eq in Hd. injection Hd as <-.
      rewrite no_new_edges. exact (Hno _ _ (Hok _ _ _ Hrow)).
    - rewrite lookup_insert_ne // in Hd. exact (Hno _ _ Hd).
  Qed.
End Finalizer.
