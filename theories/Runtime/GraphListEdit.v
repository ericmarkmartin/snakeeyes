From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Mutation
  SequenceStorage SequenceProducts GraphCollection GraphCollectionAPI GraphIndex GraphList.
Import ListNotations.

(* Growth can be refused. The decision may depend on this list and
   on the current world. The two error paths acquire existing reserves.
   Deferred release is one permissible item-release behavior. *)
Record edit_profile {Id : Type} `{Countable Id} (cfg : collection_config Id) := EditProfile {
  missing : index_reserve cfg;
  admit_size : queue_state Id -> Id -> nat -> bool;
  resize_error : forall g, on_index_error (operations cfg) ResizeFailed g (memory cfg) g;
  deferred : forall x g, on_item_release (operations cfg) x g g
}.
Arguments missing {Id _ _ cfg} _.
Arguments admit_size {Id _ _ cfg} _.
Arguments resize_error {Id _ _ cfg} _.
Arguments deferred {Id _ _ cfg} _.

Inductive request (Id : Type) :=
| Replace (i : Z) (y : Id)
| Insert (where_ : option Z) (y : Id)
| Reverse.
Arguments Replace {Id} _ _.
Arguments Insert {Id} _ _.
Arguments Reverse {Id}.

Section Edits.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Local Notation table := (storage cfg).
  Local Notation state := (queue_state Id).
  Local Notation result := (api_result unit Id).
  Local Notation exc := (index_id (missing profile)).
  Implicit Types (w : state) (x y : Id) (h : sequence_header Id) (xs : list Id)
    (cmd : request Id) (i : Z).

  Definition position xs (where_ : option Z) :=
    match where_ with Some i => i | None => Z.of_nat (length xs) end.

  (* A replacement steals the incoming root. Insert and append borrow
     it. Reverse reads no second object and needs no additional space. *)
  Definition input cmd :=
    match cmd with Replace _ y | Insert _ y => Some y | Reverse => None end.
  Definition stolen cmd :=
    match cmd with Replace _ y => Some y | _ => None end.
  Definition returned cmd :=
    match cmd with Insert _ y => Some y | _ => None end.

  Definition execute w x h xs cmd : result * state :=
    match cmd with
    | Replace i y =>
        match at_index xs i with
        | Some _ => (Returned tt,edit w x h (replace_at xs i y))
        | None => (Raised exc,w)
        end
    | Insert where_ y =>
        if admit_size profile w x (S (length xs))
        then (Returned tt,edit w x h (insert_at xs (position xs where_) y))
        else (Raised (memory cfg),w)
    | Reverse => (Returned tt,edit w x h (rev xs))
    end.

  Definition action w x xs cmd :=
    match cmd with
    | Replace i y => list_replace table x xs w i y
    | Insert where_ y => array_insert table x xs w (position xs where_) y
    | Reverse => order_call table (λ _ _ _ _, False) ReverseList x xs w
    end.

  Definition input_live w cmd :=
    match input cmd with Some y => live (heap w) y | None => True end.

  Lemma correct w x h xs cmd :
    row w x h xs -> items_live (graph w) xs -> input_live w cmd ->
    let reply := execute w x h xs cmd in action w x xs cmd reply.1 reply.2.
  Proof.
    intros Hrow Hxs Hin. destruct cmd as [i y|where_ y|].
    - rewrite /execute /action. destruct (at_index xs i) as [old|] eqn:Hi.
      + eapply Replaced; first exact Hi.
        * exact (commit cfg w x h xs _ Hrow (replacement_live _ _ _ _ Hxs Hin)).
        * split; first done. exact (deferred profile _ _).
      + eapply Invalid with (mid:=w); first exact Hi.
        * split; first done. exact (deferred profile _ _).
        * by apply (failure_exact cfg (missing profile)).
    - rewrite /execute /action. destruct (admit_size profile _ _ _).
      + apply Inserted. exact (commit cfg w x h xs _ Hrow (insertion_live _ _ _ _ Hxs Hin)).
      + apply InsertFailed. split; first done. exact (resize_error profile _).
    - apply Reversed; first done. exact (commit cfg w x h xs _ Hrow (reverse_live _ _ Hxs)).
  Qed.

  Lemma append_result w x h xs y :
    execute w x h xs (Insert None y) =
    if admit_size profile w x (S (length xs))
    then (Returned tt,edit w x h (xs ++ [y]))
    else (Raised (memory cfg),w).
  Proof. by rewrite /execute /position insert_at_end. Qed.

  Lemma rejected_unchanged w x h xs cmd e after :
    execute w x h xs cmd = (Raised e,after) ->
    after = w /\ (e = exc \/ e = memory cfg).
  Proof.
    destruct cmd as [i y|where_ y|]; rewrite /execute; last discriminate.
    - destruct (at_index xs i); first discriminate. intros [= <- <-]. auto.
    - destruct (admit_size profile _ _ _); first discriminate. intros [= <- <-]. auto.
  Qed.

  Lemma other_preserved w x h xs cmd y k :
    x ≠ y -> contents table k (execute w x h xs cmd).2 y = contents table k w y.
  Proof.
    intros Hne. destruct cmd as [i value|where_ value|]; rewrite /execute.
    - destruct (at_index xs i); last done. by apply edited_other.
    - destruct (admit_size profile _ _ _); last done. by apply edited_other.
    - by apply edited_other.
  Qed.
End Edits.
