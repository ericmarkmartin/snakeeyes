From Stdlib Require Import Lia ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import ThreadIdentity.

(* The epoch is a logical generation. Deletion of a live key starts a
   new one, even if the implementation recycles the same native key. *)
Record key_phase := KeyPhase { key_epoch : nat; key_ready : bool }.
Definition dormant n := KeyPhase n false.
Definition created n := KeyPhase n true.
Definition can_create st (ok : bool) := key_ready st = true -> ok = true.
Definition after_create st (ok : bool) :=
  if ok then created (key_epoch st) else st.
Definition new_slots st (ok : bool) := negb (key_ready st) && ok.
Definition after_delete st :=
  if key_ready st then dormant (S (key_epoch st)) else st.

Definition stored_value {A : Type} (old next : A) (ok : bool) :=
  if ok then next else old.

Lemma create_again n ok :
  can_create (created n) ok -> ok = true /\ after_create (created n) ok = created n.
Proof. intros H. have -> := H eq_refl. done. Qed.

Lemma delete_again st : after_delete (after_delete st) = after_delete st.
Proof. by destruct st as [n []]. Qed.

Lemma recreate_fresh n :
  after_create (after_delete (created n)) true = created (S n) /\
  key_epoch (created n) <> key_epoch (after_create (after_delete (created n)) true).
Proof. simpl. split; [done|lia]. Qed.

Section LocalValues.
  Context {A : Type} `{Countable Native}.
  Implicit Types (n g : nat) (w u : worker_id Native)
    (m : gmap (nat * worker_id Native) A) (a b : A) (st : key_phase).

  (* Old records can be retained as ghost history. The current epoch
     and the worker's generation jointly determine which cell to use. *)
  Definition valid_history st m :=
    forall n w a, m !! (n,w) = Some a ->
      (n < key_epoch st \/ (n = key_epoch st /\ key_ready st = true))%nat.

  Definition read_local (empty_value : A) n m w := default empty_value (m !! (n,w)).
  Definition write_local n m w a := <[(n,w) := a]> m.

  Lemma fresh_epoch n m w :
    valid_history (dormant n) m -> m !! (n,w) = None.
  Proof.
    intros Hvalid. destruct (m !! (n,w)) as [a|] eqn:Hlookup; last done.
    specialize (Hvalid n w a Hlookup). simpl in Hvalid. destruct Hvalid as [|[_ Hbad]]; [lia|done].
  Qed.

  Lemma valid_creation st m ok :
    valid_history st m -> valid_history (after_create st ok) m.
  Proof.
    intros Hvalid g w a Hlookup. specialize (Hvalid g w a Hlookup).
    destruct ok; last done. destruct Hvalid as [Hlt|[Heq _]]; [left|right]; done.
  Qed.

  Lemma valid_deletion st m :
    valid_history st m -> valid_history (after_delete st) m.
  Proof.
    intros Hvalid g w a Hlookup. specialize (Hvalid g w a Hlookup).
    destruct st as [n []]; last done. left. simpl in *. lia.
  Qed.

  Lemma valid_write n m w a :
    valid_history (created n) m -> valid_history (created n) (write_local n m w a).
  Proof.
    intros Hvalid g u b. unfold write_local. rewrite lookup_insert_Some.
    intros [[[= -> ->] _]|[_ Hlookup]]; [right; done|by eapply Hvalid].
  Qed.

  Lemma read_written n m w a b : read_local b n (write_local n m w a) w = a.
  Proof. by rewrite /read_local /write_local lookup_insert_eq. Qed.

  Lemma other_worker n m w u a b :
    w <> u -> read_local b n (write_local n m w a) u = read_local b n m u.
  Proof. intros Hne. rewrite /read_local /write_local lookup_insert_ne; naive_solver. Qed.

  Lemma recycled_worker n m (id : Native) g g' a b :
    g <> g' -> m !! (n,Worker id g') = None ->
    read_local b n (write_local n m (Worker id g) a) (Worker id g') = b.
  Proof.
    intros Hne Hfresh. have Hdiff : Worker id g <> Worker id g' by intros [= Hbad].
    rewrite (other_worker _ _ _ _ _ _ Hdiff). by rewrite /read_local Hfresh.
  Qed.

  Lemma recreated_empty n m w a :
    valid_history (created n) m -> read_local a (S n) m w = a.
  Proof.
    intros Hvalid. rewrite /read_local.
    by rewrite (fresh_epoch _ _ _ (valid_deletion _ _ Hvalid)).
  Qed.
End LocalValues.
