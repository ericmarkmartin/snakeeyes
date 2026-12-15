From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Calls Comparison ComparisonTrace
  Mutation SequenceStorage IdentityTable HashProbe TableLookup SetInsertion SetAdd SetRemoval
  SetStorage SetPrefix.

(* An alternative set implementation using a compact linear prefix.
   Hashing is constant. Every distinct comparison takes the real
   collision branch and returns false. No callback mutates the heap.
   Dead objects may remain allocated after their last root disappears. *)
Section Linear.
  Context `{Countable Id} {maximum : Z}.
  Variable common : hash_value maximum.
  Variables target negative empty_error : Id.
  Implicit Types (w : set_world Id) (x key resident : Id) (p : set_payload Id) (t : hash_table Id).

  Definition current w x :=
    match stored_set w x with Some p => p | None => fresh_set end.
  Definition table w x := buckets (current w x).
  Definition cursor w x := pop_start (current w x).

  Definition write w x p :=
    match sets w !! x with
    | Some (header,_) => put_set w x header p
    | None => w
    end.

  Definition registered w x := is_Some (sets w !! x).
  Definition valid w x := x = target /\ registered w x /\ exists xs, valid_prefix common (table w x) xs.

  Lemma known_current w x header p :
    sets w !! x = Some (header,p) -> current w x = p.
  Proof. intros Hx. by rewrite /current /stored_set Hx. Qed.

  Lemma registered_write w x p :
    registered w x -> registered (write w x p) x.
  Proof.
    intros [[header old] Hx]. rewrite /write Hx.
    exists (header,p). apply updated_set.
  Qed.

  Lemma written w x p :
    registered w x -> current (write w x p) x = p.
  Proof.
    intros [[header old] Hx]. rewrite /write Hx.
    exact (known_current _ _ _ _ (updated_set _ _ _ _)).
  Qed.

  Lemma valid_target w header p xs :
    sets w !! target = Some (header,p) ->
    valid_prefix common (buckets p) xs -> valid w target.
  Proof.
    intros Hx Hl. split; first done. split; first by exists (header,p).
    exists xs. by rewrite /table (known_current _ _ _ _ Hx).
  Qed.

  (* Only the negative comparison object is observed at this boundary.
     The positive answer is handled by the identity shortcut. *)
  Definition comparisons : comparison_model (set_world Id) Id Id := {|
    identical := identity_key;
    truth_object := λ _, negative;
    not_implemented := negative;
    unicode_view := λ _ _, None;
    enter_comparison := succeed tt;
    prefer_reverse := λ _ _ _, false;
    try_compare := λ _ _ _, succeed (Some negative);
    unsupported := λ _ _ _ _ _ _, False;
    truth_and_release := λ _, succeed false
  |}.

  Definition probes : probe_protocol (set_world Id) Id nat Id maximum := {|
    order := linear;
    contents := λ _, table;
    compute_hash := λ _, succeed common;
    comparison := comparisons;
    local_equal := λ _ _ _ _, None;
    release_key := λ _ _ w after, after = w
  |}.

  (* Growth keeps the row indices valid, including the pop cursor and
     tombstones. This implementation assumes successful allocation. *)
  Definition expanded t n :=
    HashTable (S (token t)) (capacity t + Z.abs n + 1) (bucket_index t) (row t).
  Definition overwrite w x t := write w x (SetPayload t (cursor w x)).
  Definition grow w x n := overwrite w x (expanded (table w x) n).
  Definition backend : set_backend (set_world Id) Id Id := {|
    store_table := λ x t w after, after = overwrite w x t;
    resize := λ x n w out after, out = Returned tt /\ after = grow w x n
  |}.
  Definition removal : removal_backend (set_world Id) Id Id := {|
    finger := cursor;
    small_table := λ _ _, 0;
    write_set := λ x t n w after, after = write w x (SetPayload t n);
    missing := λ w e after, e = empty_error /\ after = w
  |}.
  Definition data : table_model (set_world Id) Id Id := {|
    table_family := λ kind w x, kind = SetTable /\ valid w x;
    mutable_set := valid;
    find_key := λ _ _ _ _ _ _, False;
    remove_key := λ _ _ _ _, False;
    add_key := λ _ _ _ _ _, False;
    empty_set := λ _ _ _, False;
    pop_key := λ _ _ _ _, False
  |}.
  Definition model := inserting probes backend (removing probes removal data).

  Lemma equality_at w resident key :
    effect_at (compare_bool comparisons Equal resident key) w
      (Returned (identity_key resident key)) w.
  Proof.
    destruct (identity_key resident key) eqn:Heq.
    - intros out after. by rewrite /compare_bool /identity_result /= Heq.
    - apply (interpreted_at comparisons Equal resident key w w negative w);
        [by rewrite /identity_shortcut /= Heq|by intros|by intros|by intros].
  Qed.

  Lemma collisions_safe x key : collision_safe probes SetTable x key valid.
  Proof.
    intros h pos w stamp i resident b mid Hvalid _ Htest.
    have Hcmp := cleanup_at (compare_bool comparisons Equal resident key)
      (release_key probes) resident w _ w w (equality_at w resident key) ltac:(by intros).
    apply Hcmp in Htest as [_ ->]. done.
  Qed.
End Linear.
