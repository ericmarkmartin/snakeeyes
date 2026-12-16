From Stdlib Require Import Lia ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Interop NativeExamples.
From SnakeEyes.Iris Require Import Allocation.
From SnakeEyes.Palladium Require Import ExpressionFrame FrameChecked FrameCaller FrameThunk NestedCalls.

(* The registry is finite at each depth. The thunk and code ranges
   are disjoint, with a separate code identity for each constant pool. *)
Definition nest_meta := ObjectRecord 0 (ClassBases []) ∅ [].
Definition nest_object := ObjectRecord 0 Ordinary ∅ [].
Definition nest_heap (depth : nat) (_ : unit) : object_heap nat :=
  <[0 := Some nest_meta]> (gset_to_gmap (Some nest_object)
    (list_to_set (seq 1 (17 + depth + depth)) : gset nat)).

Lemma nest_live depth w x :
  x ≤ 17 + depth + depth -> live (nest_heap depth w) x.
Proof.
  intros Hx. destruct x.
  - exists nest_meta. by rewrite /object_at /nest_heap lookup_insert.
  - exists nest_object. rewrite /object_at /nest_heap lookup_insert_ne; last lia.
    rewrite lookup_gset_to_gmap_Some elem_of_list_to_set elem_of_seq. split; [lia|done].
Qed.

Lemma nest_closed depth w : heap_closed (nest_heap depth w).
Proof.
  have Hclass : is_class (nest_heap depth w) 0.
  { exists nest_meta, []. by rewrite /object_at /nest_heap lookup_insert. }
  intros x d Hx. have Hd : d = nest_meta ∨ d = nest_object.
  { rewrite /object_at /nest_heap lookup_insert_Some lookup_gset_to_gmap_Some in Hx.
    naive_solver. }
  destruct Hd as [->| ->]; apply initial_record_valid; try done. intros y. by rewrite elem_of_nil.
Qed.

Lemma nest_checks depth fails k f xs w :
  route_at depth f xs w = PythonFrame k ->
  check_frame (nested_bodies depth fails k) (length xs) = true ∧
  Forall (live (nest_heap depth w)) (body_roots (nested_bodies depth fails k)).
Proof.
  unfold route_at, nested_route. destruct xs as [|x [|y [|z xs]]]; try done.
  - case_bool_decide as H; last done. intros [= <-].
    split; first apply check_thunk.
    change (Forall (live (nest_heap depth w)) [thunk_code_id depth (f-16);
      (next_method fails (f-16)).1; (next_method fails (f-16)).2]).
    unfold thunk_code_id, thunk_id in *. destruct (f - 16) eqn:Hn; destruct fails;
      repeat constructor; apply nest_live; cbn [next_method fst snd]; unfold thunk_id; lia.
  - by repeat case_bool_decide.
  - case_bool_decide; last done. intros [= <-]. split; first done.
    change (Forall (live (nest_heap depth w)) [14]). constructor; last done. apply nest_live. lia.
Qed.

Lemma nest_inputs depth w :
  Forall (live (nest_heap depth w)) [13;10;thunk_id depth].
Proof. repeat constructor; apply nest_live; unfold thunk_id; lia. Qed.
