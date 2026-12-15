From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop OnError Number
  HashInteger Calls ComparisonTrace Mutation ProbeOrder HashProbe SetInsertion SetAdd SetRemoval.

(* A small CPython-layout example. Keys 32 and 33 have a common hash
   and trigger the scripted equality callback. Other keys are small
   nonnegative integers with their ordinary hash. *)
Inductive failure := OutOfMemory | EmptySet.
Inductive scenario := Ordinary | RemoveResident | FillDummy | Refill.
Inductive event :=
| Hash (key : nat)
| EqualKeys (resident query : nat)
| Release (key : nat)
| Resize (minimum : Z)
| Missing.

Record state := State {
  table : hash_table nat;
  cursor : Z;
  mode : scenario;
  history : list event
}.

Definition receiver := 100.
Definition initial t action := State t 0 action [].
Definition updated w t n := State t n (mode w) (history w).
Definition replace_table w t := updated w t (cursor w).
Definition emit w e := State (table w) (cursor w) (mode w) (history w ++ [e]).
Definition empty := empty_table (O := nat) 0.
Definition hash x := match x with
  | 32 | 33 => callback_hash domain64 0
  | _ => integer_hash domain64 (Z.of_nat x)
  end.
Definition put t i key := linked t (Unused i) key (hash key).
Definition placed w i key := replace_table w (put (table w) i key).
Definition hashed key w := emit w (Hash key).

Definition compare resident key w :=
  let w' := emit w (EqualKeys resident key) in
  match mode w, history w with
  | RemoveResident, [Hash 33] => replace_table w' (unlinked (table w') 0)
  | FillDummy, [Hash 33] => placed (hashed 8 w') 0 8
  | _, _ => w'
  end.

Definition release key w :=
  let w' := emit w (Release key) in
  match key, mode w with
  | 1, Refill => placed (hashed 5 w') 5 5
  | _, _ => w'
  end.

Definition comparisons : comparison_model state nat failure := {|
  identical := Nat.eqb;
  truth_object := λ b, if b then 200 else 201;
  not_implemented := 202;
  unicode_view := λ _ _, None;
  enter_comparison := succeed tt;
  prefer_reverse := λ _ _ _, false;
  try_compare := λ _ x y w out after, out = Returned (Some 201) /\ after = compare x y w;
  unsupported := λ _ _ _ _ _ _, False;
  truth_and_release := λ v, succeed (Nat.eqb v 200)
|}.

Definition probes : probe_protocol state nat perturb_cursor failure (2^63-1) := {|
  order := cpython_order (2^63-1);
  contents := λ _ w _, table w;
  compute_hash := λ key w out after, out = Returned (hash key) /\ after = hashed key w;
  comparison := comparisons;
  local_equal := λ _ _ _ _, None;
  release_key := λ key _ w after, after = release key w
|}.

(* The only requested resize in these traces is forced to fail. *)
Definition backend : set_backend state nat failure := {|
  store_table := λ _ t w after, after = replace_table w t;
  resize := λ _ n w out after, out = Raised OutOfMemory /\ after = emit w (Resize n)
|}.
Definition removal : removal_backend state nat failure := {|
  finger := λ w _, cursor w;
  small_table := λ _ _, 0;
  write_set := λ _ t n w after, after = updated w t n;
  missing := λ w e after, e = EmptySet /\ after = emit w Missing
|}.
Definition data : table_model state nat failure := {|
  table_family := λ kind _ x, kind = SetTable /\ x = receiver;
  mutable_set := λ _ x, x = receiver;
  find_key := λ _ _ _ _ _ _, False;
  remove_key := λ _ _ _ _, False;
  add_key := λ _ _ _ _ _, False;
  empty_set := λ _ _ _, False;
  pop_key := λ _ _ _ _, False
|}.
Definition model := inserting probes backend (removing probes removal data).

Definition look key := search probes receiver key (hash key).
Definition step key := insertion_step probes receiver key (hash key).
Definition begin key := SetInsertion.start probes receiver (hash key).
Definition cursor_at (key : nat) i remembered : set_cursor perturb_cursor :=
  (Perturb i (hash_Z (hash key)) 0,remembered).
Definition later i remembered : set_cursor perturb_cursor := (Perturb i 0 0,remembered).

Lemma false_equality w :
  effect_at (compare_bool comparisons Equal 32 33) w (Returned false) (compare 32 33 w).
Proof.
  apply (interpreted_at comparisons Equal 32 33 w w 201 (compare 32 33 w));
    [done|by intros|by intros|by intros].
Qed.

Lemma hash_once key w :
  effect_at (compute_hash probes key) w (Returned (hash key)) (hashed key w).
Proof. by intros. Qed.

Definition published w key slot := replace_table w (linked (table w) slot key (hash key)).
Definition growth w key slot := resize_request slot (table (published w key slot)).

Lemma link_at w key slot req after :
  publish probes backend receiver key (hash key) slot w req after <->
  req = growth w key slot /\ after = published w key slot.
Proof.
  split.
  - intros [-> [_ ->]]. done.
  - intros [-> ->]. done.
Qed.

Lemma publish_after w key slot mid :
  effect_at (look key) (hashed key w) (Returned (Some slot)) mid ->
  forall out after, add_key model receiver key w out after <->
    maybe_resize backend receiver (growth mid key slot)
      (published mid key slot) out after.
Proof.
  intros Hsearch out after.
  rewrite /model /= (insert_at probes backend receiver key _ _ _ _ _ (hash_once key w) Hsearch).
  split.
  - intros (n & done_world & Hlink & Hgrow). by apply link_at in Hlink as [-> ->].
  - intros Hgrow. exists (growth mid key slot),(published mid key slot).
    split; last exact Hgrow. by apply link_at.
Qed.

Lemma publish_at w key slot :
  effect_at (look key) (hashed key w) (Returned (Some slot)) (hashed key w) ->
  forall out after, add_key model receiver key w out after <->
    maybe_resize backend receiver (growth (hashed key w) key slot)
      (published (hashed key w) key slot) out after.
Proof. exact (publish_after w key slot _). Qed.

Definition inspect key := inspect_slot probes receiver key (hash key).
Definition walking key := iterate (step key).

Lemma step_at key c w d :
  inspect key c w = Direct d ->
  forall out after, walking key c w out after <-> EffectLoop.resume (step key) (Returned d) w out after.
Proof. intros Hstep. apply iterate_at. by apply direct_at. Qed.

Lemma advance_at key c w c' :
  inspect key c w = Direct (inl c') ->
  forall out after, walking key c w out after <-> walking key c' w out after.
Proof. exact (step_at _ _ _ _). Qed.

Lemma stop_at key c w dest :
  inspect key c w = Direct (inr dest) ->
  effect_at (walking key c) w (Returned dest) w.
Proof. intros Hstop out after. by rewrite (step_at _ _ _ _ Hstop). Qed.

Lemma first_at key w out after :
  look key w out after <-> walking key (begin key w) w out after.
Proof. done. Qed.
