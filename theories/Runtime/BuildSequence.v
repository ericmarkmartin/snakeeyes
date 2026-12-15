From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction TuplePack
  BuildValue BuildDrain BuildGroup BuildPayload.

(* The private prefix is kept outside the visible world. Installed
   edges become visible together on publication. This specialization
   requires a container that does not escape during construction. *)
Definition cursor (O : Type) := (O * list O)%type.
Definition singleton_empty kind (n : nat) :=
  match kind,n with TuplePayload,0 => true | _,_ => false end.

Section Sequence.
  Context {W O E : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Local Notation constructors := (construction (tuples m)).
  Local Notation arrays := (Construction.arrays constructors).
  Local Notation empty := (empty_tuple (tuples m)).

  Definition visible kind w x xs := contents arrays kind w x = Some xs.

  Definition start kind n : effect W (cursor O) E := λ w out after,
    match out with
    | Returned r => r.2 = [] /\
        if singleton_empty kind n
        then r.1 = empty w /\ after = w /\ visible kind w r.1 []
        else create constructors kind (Z.of_nat n) w (Returned r.1) after
    | Raised e => singleton_empty kind n = false /\
        create constructors kind (Z.of_nat n) w (Raised e) after
    end.

  Definition put (r : cursor O) x (w : W) (next : cursor O) after :=
    next = (r.1,r.2 ++ [x]) /\ after = w.

  Definition finish kind (r : cursor O) w x after :=
    x = r.1 /\
    if singleton_empty kind (length r.2)
    then after = w /\ visible kind w x []
    else exists ready, install constructors kind x (Some <$> r.2) w ready /\
      visible kind ready x r.2 /\
      match kind with
      | ListPayload => after = ready
      | TuplePayload => publish_tuple (tuples m) x ready after /\ visible kind after x r.2
      end.

  Definition rollback (r : cursor O) e := dispose m (rev r.2) e.
  Definition storage kind := Sequence (start kind) put (finish kind) rollback.

  Lemma private_laws kind : storage_laws (storage kind) snd (visible kind).
  Proof.
    constructor.
    - intros n w r mid [H _]. exact H.
    - by intros r x w last after [-> _].
    - intros [r xs] w x after [-> H]. destruct kind,xs; simpl in *.
      + by destruct H as (ready & _ & Hv & ->).
      + by destruct H as (ready & _ & Hv & ->).
      + by destruct H as [-> Hv].
      + by destruct H as (ready & _ & _ & _ & Hv).
  Qed.

  Lemma private_drop kind : immediate_drop m (storage kind) snd.
  Proof. by intros r e w after H. Qed.

  Lemma fill_values kind xs r w out after :
    BuildGroup.fill m replace (storage kind) (transfers xs) r w out after <->
    exists x, out = Returned x /\ finish kind (r.1,r.2 ++ xs) w x after.
  Proof.
    revert r. induction xs as [|x xs IH]; intros [id old].
    - by rewrite /= app_nil_r.
    - split.
      + intros (result & mid & [-> ->] & next & written & [-> ->] & H).
        apply IH in H. by rewrite /= -app_assoc in H.
      + intros H. exists (Returned x),w. split; first done.
        exists (id,old ++ [x]),w. split; first done. apply IH. by rewrite /= -app_assoc.
  Qed.

  Local Notation sequence_of kind xs := (group m replace (storage kind) (transfers xs)).

  Lemma make_values kind xs w out after :
    sequence_of kind xs w out after <->
    match out with
    | Returned x => exists mid, start kind (length xs) w (Returned (x,[])) mid /\
                              finish kind (x,xs) mid x after
    | Raised e => exists original mid, start kind (length xs) w (Raised original) mid /\
                            ignore_arguments m (moved xs) mid original e after
    end.
  Proof.
    have Hl : length (@transfers W O E xs) = length xs by rewrite /transfers length_fmap.
    unfold group. rewrite Hl. split.
    - intros ([[id previous]|error] & mid & Ha & H).
      + apply fill_values in H as (x & -> & H). destruct Ha as [Hp Ha].
        simpl in Hp. subst previous. destruct H as [-> H]. by exists mid.
      + destruct H as (e & -> & Hd). exists error,mid. split; first done. by apply moved_equiv in Hd.
    - destruct out as [x|e].
      + intros (mid & Ha & Hf). exists (Returned (x,[])),mid. split; first done.
        apply fill_values. by exists x.
      + intros (original & mid & Ha & Hignore). exists (Raised original),mid.
        split; first done. exists e. split; first done. by apply moved_equiv.
  Qed.

  Lemma moved_items (xs : list O) : (moved xs).*2 = xs.
  Proof. induction xs as [|x xs IH]; first done. exact (f_equal (cons x) IH). Qed.

  Lemma list_returned xs w x after :
    sequence_of ListPayload xs w (Returned x) after <->
    complete_build constructors ListPayload xs w (Returned x) after.
  Proof.
    rewrite make_values. split.
    - intros (start & [_ Ha] & _ & ready & Hi & Hv & ->). by exists start.
    - intros (start & Ha & Hi & Hv). exists start.
      split; first done. split; first done. by exists after.
  Qed.

  Lemma tuple_returned xs w x after :
    sequence_of TuplePayload xs w (Returned x) after <->
    pack (tuples m) xs w (Returned x) after.
  Proof.
    rewrite make_values. destruct xs as [|y xs]; split.
    - intros (start & (_ & He & -> & Hv) & _ & -> & _). simpl in He. subst. done.
    - intros ([= ->] & -> & H). by exists w.
    - intros (start & [_ Ha] & _ & ready & Hi & Hv & Hpub).
      exists ready. split; last done. by exists start.
    - intros (ready & (start & Ha & Hi & Hv) & Hpub).
      exists start. split; first done. split; first done. by exists ready.
  Qed.

  Lemma tuple_raised xs w e after :
    sequence_of TuplePayload xs w (Raised e) after <->
    exists err mid, pack (tuples m) xs w (Raised err) mid /\
                    ignore_arguments m (moved xs) mid err e after.
  Proof.
    rewrite make_values. destruct xs as [|x xs]; split.
    - by intros (err & mid & [H _] & _).
    - by intros (err & mid & [H _] & _).
    - intros (err & mid & [_ Ha] & Hignore). exists err,mid. split; last done.
      exists mid. split; last done. by exists mid.
    - intros (err & mid & (ready & (start & Ha & ->) & ->) & Hignore).
      by exists err,start.
  Qed.

  (* This specialization has no extra allocation, callback, or cleanup
     cases compared with the original object-only contract. *)
  Theorem tuple_equiv xs w out after :
    sequence_of TuplePayload xs w out after <->
    build m ExplicitTuple (moved xs) w out after.
  Proof.
    change (sequence_of TuplePayload xs w out after <-> build_tuple m (moved xs) w out after).
    rewrite /build_tuple moved_items. destruct out; [apply tuple_returned|apply tuple_raised].
  Qed.

  Theorem automatic_equiv xs w out after :
    automatic m replace (storage TuplePayload) (transfers xs) w out after <->
    build m Automatic (moved xs) w out after.
  Proof.
    destruct xs as [|x [|y rest]]; try done. exact (tuple_equiv (x :: y :: rest) w out after).
  Qed.
End Sequence.
