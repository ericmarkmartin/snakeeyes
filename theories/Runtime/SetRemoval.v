From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects OnError Number Mutation HashProbe
  TableLookup SetAdd.

(* The small table has eight buckets. A clear restores that table
   before dropping the retired keys and leaves the pop finger alone. *)
Definition empty_table {O} stamp : hash_table O :=
  HashTable stamp 8 (λ _, EmptyBucket) (λ _, None).

Definition unlinked {O} (t : hash_table O) i :=
  HashTable (token t) (capacity t)
    (λ j, if Z.eqb j i then DeletedBucket else bucket_index t j)
    (λ j, if Nat.eqb j (Z.to_nat i) then None else row t j).

Definition resident_at {O} (t : hash_table O) i :=
  match bucket_index t i with
  | Occupied index => option_map (λ r, (i,resident_key r)) (row t index)
  | _ => None
  end.

Definition members {O} (t : hash_table O) :=
  snd <$> omap (λ j, resident_at t (Z.of_nat j)) (indices t).

Definition from_finger {O} (t : hash_table O) finger :=
  omap (λ j, resident_at t ((finger + Z.of_nat j) mod capacity t)%Z) (indices t).
Definition next {O} (t : hash_table O) finger := hd_error (from_finger t finger).

Lemma unlinked_empty {O} (t : hash_table O) i :
  bucket_index (unlinked t i) i = DeletedBucket /\ row (unlinked t i) (Z.to_nat i) = None.
Proof. by rewrite /unlinked /= Z.eqb_refl Nat.eqb_refl. Qed.

Lemma unlinked_other {O} (t : hash_table O) i j :
  j ≠ i -> bucket_index (unlinked t i) j = bucket_index t j.
Proof. intros Hne. by rewrite /unlinked /= (proj2 (Z.eqb_neq _ _) Hne). Qed.

Lemma next_member {O} (t : hash_table O) finger i v :
  next t finger = Some (i,v) -> resident_at t i = Some (i,v).
Proof.
  rewrite /next /from_finger. generalize (indices t).
  intros xs. induction xs as [|j xs IH]; first done.
  simpl. destruct (resident_at t ((finger + Z.of_nat j) mod capacity t)%Z) as [[k r]|] eqn:Hread; last by apply IH.
  intros [= -> ->]. rewrite /resident_at in Hread.
  destruct (bucket_index t ((finger + Z.of_nat j) mod capacity t)%Z) as [| |index] eqn:Hslot; try discriminate.
  destruct (row t index) as [entry|] eqn:Hrow; last discriminate.
  injection Hread as <- <-. by rewrite /resident_at Hslot Hrow.
Qed.

Record removal_backend (W O E : Type) := {
  finger : W -> O -> Z;
  small_table : W -> O -> nat;
  write_set : O -> hash_table O -> Z -> W -> W -> Prop;
  missing : W -> E -> W -> Prop
}.
Arguments finger {W O E} _.
Arguments small_table {W O E} _.
Arguments write_set {W O E} _.
Arguments missing {W O E} _.

Section Removal.
  Context {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable r : removal_backend W O E.
  Local Notation table w x := (contents m SetTable w x).
  Local Notation cursor w x := (finger r w x).
  Local Notation release := (release_key m).

  Definition replace x t n w after :=
    write_set r x t n w after /\ table after x = t /\ cursor after x = n.

  Definition detach x w after :=
    replace x (empty_table (small_table r w x)) (cursor w x) w after.

  Definition clear x w after :=
    exists mid, detach x w mid /\ release_all release (members (table w x)) None mid after.

  Definition withdraw x key w after :=
    exists i, resident_at (table w x) i = Some (i,key) /\
      replace x (unlinked (table w x) i) (cursor w x) w after.

  Definition discard x key w after :=
    exists mid, withdraw x key w mid /\ release key None mid after.

  Definition selected w x := next (table w x) (cursor w x).

  Definition pop x : effect W O E := λ w,
    match selected w x with
    | Some (i,key) => λ out after, out = Returned key /\
        replace x (unlinked (table w x) i) (i + 1)%Z w after
    | None => reject (missing r) w
    end.

  Lemma pop_returned x w key after :
    pop x w (Returned key) after ->
    exists i, selected w x = Some (i,key) /\ resident_at (table w x) i = Some (i,key) /\
      bucket_index (table after x) i = DeletedBucket /\ cursor after x = (i + 1)%Z.
  Proof.
    rewrite /pop. destruct (selected w x) as [[i v]|] eqn:Hs;
      last by intros (e & He & _); discriminate.
    intros [He [_ [Htable Hfinger]]]. injection He as ->. exists i.
    rewrite Htable. split; first done. split; first by apply (next_member _ (cursor w x)).
    split; [apply unlinked_empty|done].
  Qed.

  Lemma pop_raised x w e after :
    pop x w (Raised e) after <-> selected w x = None /\ missing r w e after.
  Proof.
    rewrite /pop. destruct (selected w x) as [[i v]|] eqn:Hs.
    - split; intros [He _]; discriminate.
    - split; [by intros (err & [= ->] & Hmiss)|by intros [_ H]; exists e].
  Qed.

  Lemma empty_before_release x w after :
    clear x w after -> exists mid, members (table mid x) = [] /\ cursor mid x = cursor w x /\
      release_all release (members (table w x)) None mid after.
  Proof.
    intros (mid & [_ [Ht Hf]] & Hrelease). exists mid. by rewrite Ht.
  Qed.

  Variable data : table_model W O E.
  Definition removing : table_model W O E := {|
    table_family := table_family data;
    mutable_set := mutable_set data;
    find_key := resident_lookup m;
    remove_key := discard;
    add_key := add_key data;
    empty_set := clear;
    pop_key := pop
  |}.
End Removal.
