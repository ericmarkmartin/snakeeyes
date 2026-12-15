From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Dictionary Mutation.

(* This operation is a client of two independent dictionary calls.
   It returns the value seen by the first call, even if a later
   callback changes which row the second call actually removes. *)
Section Take.
  Context {W O E : Type}.
  Variable reads : dict_model W O E.
  Variable writes : write_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable x key : O.
  Local Notation get := (lookup_value reads x key).
  Local Notation remove := (write_call writes DictWrite x key None).

  Definition deliver found : effect W (option O) E :=
    match found with
    | None => succeed None
    | Some v => on_error release v (chain remove (fun _ => succeed (Some v)))
    end.

  Definition take_item := chain get deliver.
  Definition deletable w :=
    forall v mid, get w (Returned (Some v)) mid -> is_dictionary writes mid x.

  Lemma take_success w v mid after :
    get w (Returned (Some v)) mid -> remove mid (Returned tt) after ->
    take_item w (Returned (Some v)) after.
  Proof.
    intros Hget Hdel. exists (Returned (Some v)), mid. split; first done.
    by exists (Returned tt), after.
  Qed.

  Lemma take_miss w after :
    get w (Returned None) after -> take_item w (Returned None) after.
  Proof. intros Hmiss. by exists (Returned None), after. Qed.

  Lemma take_lookup_error w e after :
    get w (Raised e) after -> take_item w (Raised e) after.
  Proof. intros Hget. by exists (Raised e), after. Qed.

  Lemma take_delete_error w v mid e last after :
    get w (Returned (Some v)) mid -> remove mid (Raised e) last ->
    release v (Some e) last after -> take_item w (Raised e) after.
  Proof.
    intros Hget Hdel Hdrop. exists (Returned (Some v)), mid. split; first done.
    exists last. split; last done. by exists (Raised e),last.
  Qed.

  Lemma taken w v after :
    take_item w (Returned (Some v)) after <->
      exists mid, get w (Returned (Some v)) mid /\ remove mid (Returned tt) after.
  Proof.
    split; last by intros (mid & Hget & Hdel); eapply take_success; eassumption.
    rewrite /take_item chain_returned.
    intros ([found|] & mid & Hget & Hdeliver); last by destruct Hdeliver as [He _]; discriminate.
    apply chain_returned in Hdeliver as ([] & last & Hdel & [= ->] & ->). by exists mid.
  Qed.

  Lemma missed w after :
    take_item w (Returned None) after <-> get w (Returned None) after.
  Proof.
    split; last by apply take_miss.
    rewrite /take_item chain_returned. intros ([v|] & mid & Hget & Hdeliver).
    - apply chain_returned in Hdeliver as ([] & last & _ & He & _). discriminate.
    - by destruct Hdeliver as [_ ->].
  Qed.

  Lemma failed w e after :
    take_item w (Raised e) after <->
    get w (Raised e) after \/
      exists v mid last, get w (Returned (Some v)) mid /\
        remove mid (Raised e) last /\ release v (Some e) last after.
  Proof.
    split.
    - rewrite /take_item chain_raised.
      intros [Hget|([v|] & mid & Hget & Hdeliver)];
        [by left| |by destruct Hdeliver as [He _]; discriminate].
      destruct Hdeliver as (last & Hdel & Hdrop).
      apply chain_raised in Hdel as [Hdel|([] & _ & _ & He & _)]; last discriminate.
      right. by exists v,mid,last.
    - intros [Hget|(v & mid & last & Hget & Hdel & Hdrop)]; first by apply take_lookup_error.
      eapply take_delete_error; eassumption.
  Qed.
End Take.
