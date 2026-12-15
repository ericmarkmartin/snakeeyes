From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Result Indexed Slices SequenceStorage
  SequenceProducts GraphCollection GraphCollectionAPI GraphIndex GraphList GraphSplice.
Import ListNotations.

Section Preparation.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable space : splice_capacity cfg.
  Local Notation table := (storage cfg).
  Local Notation state := (queue_state Id).
  Local Notation entries := (api_result (list Id) Id).
  Implicit Types (w : state) (x y : Id) (h : sequence_header Id)
    (input : option Id) (xs : list Id) (out : entries).

  (* The fallback may execute arbitrary iteration. It must leave
     a valid current list if the replacement conversion succeeds. *)
  Definition ready x out w :=
    match out with
    | Returned ys => items_live (graph w) ys /\ exists h xs, row w x h xs
    | Raised _ => True
    end.

  Definition fast w x xs input : option entries :=
    match input with
    | None => Some (Returned [])
    | Some y =>
        if bool_decide (x = y) then Some (self cfg space w x xs)
        else Returned <$> exact_input cfg w y
    end.

  Definition choose w (a : Id * option Id) :=
    (λ xs, fast w a.1 xs a.2) <$> contents table ListPayload w a.1.

  Lemma choose_row w x h xs input :
    row w x h xs -> choose w (x,input) = Some (fast w x xs input).
  Proof.
    intros Hrow. have Hxs : contents table ListPayload w x = Some xs :=
      public_contents (operations cfg) _ _ _ _ _ Hrow.
    rewrite /choose. cbn [fst snd]. by rewrite Hxs.
  Qed.

  Lemma slow w x xs input :
    fast w x xs input = None <->
      exists y, input = Some y /\ x ≠ y /\ exact_input cfg w y = None.
  Proof.
    destruct input as [y|].
    - rewrite /fast. split.
      + destruct (bool_decide (x = y)) eqn:He; first discriminate.
        apply bool_decide_eq_false in He.
        destruct (exact_input cfg w y) eqn:Hy; first discriminate. intros _. by exists y.
      + intros (v & [= <-] & Hne & Hy). by rewrite bool_decide_false // Hy.
    - split; first discriminate. by intros (y & [=] & _).
  Qed.

  Variable base : slice_model state Id Id.
  Local Notation m := (GraphSplice.model cfg space base).

  Lemma fast_sound w x h xs input out :
    row w x h xs -> consistent (graph w) -> heap_closed (heap w) ->
    fast w x xs input = Some out ->
    prepare_items m x input w out w /\ ready x out w /\
      (forall e, out = Raised e -> e = memory cfg).
  Proof.
    intros Hrow Hok Hclosed.
    have Hready : (exists h xs, row w x h xs) by exists h,xs.
    destruct input as [y|]; last first.
    { intros [= <-]. split; first done. split; last discriminate.
      split; last done. intros y. by rewrite elem_of_nil. }
    rewrite /fast. destruct (decide (x = y)) as [<-|Hne].
    - rewrite bool_decide_true //. intros [= <-]. split.
      + by apply (own_snapshot cfg space base _ _ _ _ _ _ Hrow).
      + rewrite /self. destruct (can_copy space w x (length xs)).
        * split; last discriminate. split; last done.
          exact (published_items_live _ _ _ _ _ Hclosed (Hok _ _ _ Hrow)).
        * split; first done. by intros e [= <-].
    - rewrite bool_decide_false //.
      destruct (exact_input cfg w y) as [ys|] eqn:Hy; last discriminate.
      intros [= <-]. split.
      + by apply (direct cfg space base w x y ys _ _ Hne Hy).
      + split; last discriminate. split; last done. by eapply exact_live.
  Qed.

  Lemma fallback w x y out after :
    x ≠ y -> exact_input cfg w y = None ->
    prepare_items m x (Some y) w out after <-> prepare base x y w out after.
  Proof.
    intros Hne Hopaque. change (source cfg space base x y w out after <->
      prepare base x y w out after).
    by rewrite /source bool_decide_false // Hopaque.
  Qed.

  Variable R : gmultiset Id -> Id -> state -> state -> Prop.

  (* Keep the observed row, the allocation decision and the full drop
     history available to clients requiring a stronger result. *)
  Definition history w rs x i j input (out : api_result unit Id) after :=
    (exists e, prepare_items m x input w (Raised e) after /\ out = Raised e) \/
    exists ys mid h xs, prepare_items m x input w (Returned ys) mid /\
      row mid x h xs /\ items_live (graph mid) xs /\ items_live (graph mid) ys /\
      trace cfg space R mid rs x h xs i j ys out after.

  Lemma erasure w rs x i j input (out : api_result unit Id) after :
    history w rs x i j input out after -> list_splice m x i j input w out after.
  Proof.
    intros [(e & Hprepare & ->)|(ys & mid & h & xs & Hprepare & Hrow & Hxs & Hys & Htrace)].
    - by apply PrepareFailed.
    - rewrite /trace in Htrace. destruct (fits cfg space mid x xs i j ys).
      + destruct Htrace as [-> [Hrelease _]].
        exact (GraphSplice.installed cfg space base w x input ys mid h xs i j after
          Hprepare Hrow Hxs Hys Hrelease).
      + destruct Htrace as [-> ->]. by apply (refused cfg space base w x input ys).
  Qed.
End Preparation.
