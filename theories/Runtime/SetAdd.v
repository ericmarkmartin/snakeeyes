From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import base decidable tactics.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Mutation HashProbe
  TableLookup SetInsertion.
Local Open Scope Z_scope.

(* Physical set tables have one row per bucket. The key is its own
   value. A deleted bucket contributes to fill but not to used. *)
Definition indices {O} (t : hash_table O) := seq 0 (Z.to_nat (capacity t)).
Definition count_buckets {O} (test : index_entry -> bool) (t : hash_table O) :=
  Z.of_nat (length (List.filter (λ i, test (bucket_index t (Z.of_nat i))) (indices t))).
Definition used {O} := @count_buckets O (λ b, match b with Occupied _ => true | _ => false end).
Definition fill {O} := @count_buckets O (λ b, match b with EmptyBucket => false | _ => true end).

Definition linked {O maximum} (t : hash_table O) (slot : set_slot) key (h : hash_value maximum) :=
  let i := slot_number slot in
  let index := Z.to_nat i in
  HashTable (token t) (capacity t)
    (λ j, if Z.eqb j i then Occupied index else bucket_index t j)
    (λ j, if Nat.eqb j index then Some (HashEntry key (hash_Z h) (Some key)) else row t j).

Lemma linked_active {O maximum} (t : hash_table O) slot key (h : hash_value maximum) :
  active_pair (linked t slot key h) (key,key).
Proof.
  exists (Z.to_nat (slot_number slot)), (HashEntry key (hash_Z h) (Some key)).
  by rewrite /linked /= Nat.eqb_refl.
Qed.

Lemma linked_other {O maximum} (t : hash_table O) slot key (h : hash_value maximum) j :
  j ≠ slot_number slot ->
  bucket_index (linked t slot key h) j = bucket_index t j.
Proof. intros Hne. by rewrite /linked /= (proj2 (Z.eqb_neq _ _) Hne). Qed.

(* The threshold and requested lower bound are computed after publishing
   the key. Reuse of a deleted bucket bypasses resizing entirely. *)
Definition minimum_size n := if 50000 <? n then n * 2 else n * 4.
Definition resize_request {O} slot (t : hash_table O) :=
  match slot with
  | Reuse _ => None
  | Unused _ =>
      if fill t * 5 <? (capacity t - 1) * 3 then None else Some (minimum_size (used t))
  end.

Record set_backend (W O E : Type) := {
  store_table : O -> hash_table O -> W -> W -> Prop;
  resize : O -> Z -> effect W unit E
}.
Arguments store_table {W O E} _.
Arguments resize {W O E} _.

Section Add.
  Context {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable backend : set_backend W O E.
  Local Notation hash := (hash_value maximum).
  Local Notation table w x := (contents m SetTable w x).
  Local Notation result := (api_result (option set_slot) E).
  Implicit Types (x key : O) (h : hash) (w : W).

  Definition publish x key h slot w request after :=
    let t := linked (table w x) slot key h in
    store_table backend x t w after /\ table after x = t /\ request = resize_request slot t.

  Definition maybe_resize x (request : option Z) :=
    match request with Some n => resize backend x n | None => succeed tt end.

  Definition commit x key h (out : result) : effect W unit E :=
    match out with
    | Returned (Some slot) => λ w status after, exists request mid,
        publish x key h slot w request mid /\ maybe_resize x request mid status after
    | Returned None => λ w status after, status = Returned tt /\ release_key m key None w after
    | Raised e => λ w status after, status = Raised e /\ release_key m key (Some e) w after
    end.

  Definition after_hash x key h : effect W unit E := λ w out after,
    exists decision mid, search m x key h w decision mid /\ commit x key h decision mid out after.

  Definition insert x key := chain (compute_hash m key) (after_hash x key).

  Variable data : table_model W O E.
  Definition inserting : table_model W O E := {|
    table_family := table_family data;
    mutable_set := mutable_set data;
    find_key := resident_lookup m;
    remove_key := remove_key data;
    add_key := insert;
    empty_set := empty_set data;
    pop_key := pop_key data
  |}.

  Lemma search_at x key h w out mid :
    effect_at (search m x key h) w out mid ->
    forall status after, after_hash x key h w status after <-> commit x key h out mid status after.
  Proof.
    intros Hsearch status after. split.
    - intros (d & first & Hrun & Hcommit). by apply Hsearch in Hrun as [-> ->].
    - intros Hcommit. exists out,mid. split; last done. by apply Hsearch.
  Qed.

  Lemma insert_at x key h w hashed out mid :
    effect_at (compute_hash m key) w (Returned h) hashed ->
    effect_at (search m x key h) hashed out mid ->
    forall status after, insert x key w status after <-> commit x key h out mid status after.
  Proof.
    intros Hhash Hsearch status after.
    by rewrite /insert (chain_at _ _ _ _ _ Hhash) (search_at _ _ _ _ _ _ Hsearch).
  Qed.

  Lemma published_active x key h slot w request after :
    publish x key h slot w request after -> active_pair (table after x) (key,key).
  Proof. intros [_ [-> _]]. by apply linked_active. Qed.

  Lemma resize_failure x key h slot w e after :
    commit x key h (Returned (Some slot)) w (Raised e) after ->
    exists n mid, publish x key h slot w (Some n) mid /\
      active_pair (table mid x) (key,key) /\ resize backend x n mid (Raised e) after.
  Proof.
    intros ([n|] & mid & Hlink & Hresize); last by destruct Hresize as [He _]; discriminate.
    exists n,mid. split; first done. split; last done. by eapply published_active.
  Qed.

  Lemma reused x key h i w out after :
    commit x key h (Returned (Some (Reuse i))) w out after <->
    out = Returned tt /\ publish x key h (Reuse i) w None after.
  Proof.
    split.
    - intros (request & mid & Hpublish & Hresize).
      destruct Hpublish as [Hstore [Htable ->]]. destruct Hresize as [-> ->]. done.
    - intros [-> Hpublish]. by exists None,after.
  Qed.
End Add.
