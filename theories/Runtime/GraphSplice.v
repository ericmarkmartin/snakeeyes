From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Slices SequenceStorage
  SequenceProducts RootDrain SequenceSplice GraphCollection GraphCollectionAPI GraphIndex GraphList
  GraphListEdit.
Import ListNotations.

(* Copying a self input, saving displaced items, and resizing the target
   are separate allocation sites. Only the final site is shared with
   ordinary list edits. *)
Record splice_capacity {Id : Type} `{Countable Id} (cfg : collection_config Id) :=
  SpliceCapacity {
    edits : edit_profile cfg;
    can_copy : queue_state Id -> Id -> nat -> bool;
    can_save : queue_state Id -> Id -> nat -> bool
  }.
Arguments edits {Id _ _ cfg} _.
Arguments can_copy {Id _ _ cfg} _ _ _ _.
Arguments can_save {Id _ _ cfg} _ _ _ _.

Section Splice.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable space : splice_capacity cfg.
  Local Notation table := (storage cfg).
  Local Notation state := (queue_state Id).
  Local Notation exc := (memory cfg).
  Implicit Types (w after : state) (x y : Id) (h : sequence_header Id)
    (xs ys : list Id) (i j : Z).

  Definition exact_input w y : option (list Id) :=
    if exact cfg ListPayload w y then contents table ListPayload w y
    else if exact cfg TuplePayload w y then contents table TuplePayload w y
    else None.

  Lemma exact_live w y ys :
    consistent (graph w) -> heap_closed (heap w) ->
    exact_input w y = Some ys -> items_live (graph w) ys.
  Proof.
    intros Hok Hclosed. rewrite /exact_input.
    destruct (exact cfg ListPayload w y).
    - apply (contents_live cfg ListPayload w y ys Hok Hclosed).
    - destruct (exact cfg TuplePayload w y); last discriminate.
      apply (contents_live cfg TuplePayload w y ys Hok Hclosed).
  Qed.

  Definition self w x xs : api_result (list Id) Id :=
    if can_copy space w x (length xs) then Returned xs else Raised exc.

  (* Empty output takes the clear path. Up to eight removed pointers
     fit on the stack. A size change can independently be refused. *)
  Definition fits w x xs i j ys :=
    let n := length (splice xs i j ys) in
    let removed := length (segment xs i j) in
    Nat.eqb n 0 ||
      ((Nat.leb removed 8 || can_save space w x removed) &&
       (Nat.eqb n (length xs) || admit_size (edits space) w x n)).

  Lemma fits_clear w x xs i j :
    (i <= 0)%Z -> (Z.of_nat (length xs) <= j)%Z -> fits w x xs i j [] = true.
  Proof. intros Hi Hj. by rewrite /fits (proj2 (whole xs i j [] Hi Hj)). Qed.

  Lemma fits_backwards w x xs i j : (j <= i)%Z -> fits w x xs i j [] = true.
  Proof.
    intros Hij. destruct (backwards xs i j Hij) as [Hempty Hsame].
    by rewrite /fits Hempty Hsame Nat.eqb_refl /= orb_true_r.
  Qed.

  Definition install w x h xs i j ys : api_result (list Id) Id * state :=
    if fits w x xs i j ys
    then (Returned (rev (segment xs i j)),edit w x h (splice xs i j ys))
    else (Raised exc,w).

  Variable base : slice_model state Id Id.

  (* Aliasing the receiver selects the snapshot path even on a
     subclass. Only other exact built-in lists and tuples can use the
     direct path. The remaining cases use the supplied conversion. *)
  Definition source x y w out after :=
    if bool_decide (x = y)
    then (exists xs, contents table ListPayload w x = Some xs /\
      out = self w x xs /\ after = w)
    else match exact_input w y with
         | Some ys => out = Returned ys /\ after = w
         | None => prepare base x y w out after
         end.

  Definition model := specialize table base source.

  Lemma own_snapshot w x h xs out after :
    row w x h xs ->
    prepare_items model x (Some x) w out after <-> out = self w x xs /\ after = w.
  Proof.
    intros Hrow. have Hxs : contents table ListPayload w x = Some xs :=
      public_contents (operations cfg) _ _ _ _ _ Hrow.
    change (source x x w out after <-> out = self w x xs /\ after = w). rewrite /source bool_decide_true //.
    split; last by intros; exists xs. intros (vs & Hvs & Hout & Hafter).
    rewrite Hxs in Hvs. by injection Hvs as <-.
  Qed.

  Lemma direct w x y ys out after :
    x ≠ y -> exact_input w y = Some ys ->
    prepare_items model x (Some y) w out after <-> out = Returned ys /\ after = w.
  Proof.
    intros Hne Hys. change (source x y w out after <-> out = Returned ys /\ after = w).
    by rewrite /source bool_decide_false // Hys.
  Qed.

  (* The target contents and bounds are selected only after conversion. *)
  Lemma refused w x input ys mid i j :
    prepare_items model x input w (Returned ys) mid ->
    list_splice model x i j input w (Raised exc) mid.
  Proof.
    intros Hprep. eapply Slices.ResizeFailed; first exact Hprep.
    split; first done. exact (resize_error (edits space) _).
  Qed.

  Lemma installed w x input ys mid h xs i j after :
    prepare_items model x input w (Returned ys) mid ->
    row mid x h xs -> items_live (graph mid) xs -> items_live (graph mid) ys ->
    release_stack table (segment xs i j) (edit mid x h (splice xs i j ys)) after ->
    list_splice model x i j input w (Returned tt) after.
  Proof.
    intros Hprep Hrow Hxs Hys Hdrop.
    eapply Spliced; first exact Hprep.
    - exact (public_contents (operations cfg) _ _ _ _ _ Hrow).
    - exact (GraphList.commit cfg mid x h xs _ Hrow (spliced_live _ _ _ _ _ Hxs Hys)).
    - exact Hdrop.
  Qed.

  Variable R : gmultiset Id -> Id -> state -> state -> Prop.

  Definition trace w rs x h xs i j ys out after :=
    if fits w x xs i j ys then
      let retired := segment xs i j in
      let mid := edit w x h (splice xs i j ys) in
      out = Returned tt /\ release_stack table retired mid after /\
        RootDrain.drops R rs (rev retired) mid after
    else out = Raised (memory cfg) /\ after = w.
End Splice.
