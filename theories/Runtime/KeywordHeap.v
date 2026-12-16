From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Tracing Result Effects Text TupleView
  ParseArgs ParseKeywords KeywordCode KeywordFlow KeywordRun KeywordEdit.

(* A closed object graph. Each current dictionary row contributes its
   key and value edges. The earlier value has no other incoming edge
   and no root. The tuple, dictionary, possible insertion values, keys
   and two reserved exceptions are protected by the surrounding call. *)
Definition tuple := 6%nat.
Definition dictionary := 7%nat.
Definition key_id (key : text) :=
  if bool_decide (key = kw_x) then 8%nat else
  if bool_decide (key = kw_y) then 9%nat else 10%nat.
Definition plain : object_record nat := ObjectRecord 0 Ordinary ∅ [].
Definition table mode changed :=
  ObjectRecord 0 Ordinary ∅
    (flat_map (λ entry, [key_id entry.1;entry.2]) (rows mode changed)).

Definition pool : object_heap nat :=
  <[tuple := Some (ObjectRecord 0 (TupleItems [first]) ∅ [])]>
  (<[first := Some plain]>
  (<[early := Some plain]>
  (<[late := Some plain]>
  (<[lookup_error := Some plain]>
  (<[type_error := Some plain]>
  (<[8 := Some plain]>
  (<[9 := Some plain]>
  (<[10 := Some plain]>
  (<[0 := Some (ObjectRecord 0 (ClassBases []) ∅ [])]> ∅))))))))).

Definition image mode changed := <[dictionary := Some (table mode changed)]> pool.
Definition heap w :=
  let h := image (behavior w) (compared w) in
  if gone (behavior w) (compared w) then <[early := None]> h else h.

Definition reserved : gmultiset nat :=
  {[+ tuple +]} ⊎ {[+ dictionary +]} ⊎ {[+ late +]} ⊎ {[+ lookup_error +]} ⊎
  {[+ type_error +]} ⊎ {[+ 8 +]} ⊎ {[+ 9 +]} ⊎ {[+ 10 +]}.

Lemma absent_root : early ∉ reserved.
Proof.
  rewrite /reserved /early !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  unfold tuple,dictionary,late,lookup_error,type_error. naive_solver.
Qed.
Lemma image_closed mode changed : heap_closed (image mode changed).
Proof. apply check_closed_exact. by destruct mode,changed; vm_compute. Qed.

Lemma closed w : heap_closed (heap w).
Proof.
  destruct w as [mode changed history]. apply check_closed_exact.
  by destruct mode,changed; vm_compute.
Qed.

Lemma table_edges mode changed : object_at (image mode changed) dictionary (table mode changed).
Proof. by rewrite /object_at /image lookup_insert_eq. Qed.

Lemma attached mode changed : object_at (image mode changed) early plain.
Proof. by rewrite /object_at /image lookup_insert_ne. Qed.

Lemma rooted_at w : rooted (heap w) reserved.
Proof.
  intros x. rewrite /reserved !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  destruct w as [mode changed history].
  intros [[[[[[[-> | ->] | ->] | ->] | ->] | ->] | ->] | ->]; apply check_live_exact;
    by destruct mode,changed; vm_compute.
Qed.

Lemma source_live w : live (heap w) first.
Proof. apply check_live_exact. destruct w as [mode changed history]. by destruct mode,changed. Qed.
Lemma type_live w : live (heap w) type_error.
Proof. apply check_live_exact. destruct w as [mode changed history]. by destruct mode,changed. Qed.
Lemma tuple_source w : read_tuple (heap w) tuple = Some [first].
Proof. destruct w as [mode changed history]. by destruct mode,changed. Qed.

Definition change w after :=
  behavior after = behavior w /\ (compared w = true -> compared after = true).

Lemma compare_change key w :
  change w (compare_key key w).2.
Proof.
  destruct w as [mode changed history]. rewrite /compare_key.
  destruct (bool_decide _) eqn:H; last done. by destruct mode,changed.
Qed.

Lemma key_live key w x :
  find_key key w = Some x -> live (heap w) x.
Proof.
  rewrite /find_key. destruct (List.find _ _) as [[name value]|] eqn:Hget; last done.
  intros [= <-]. apply List.find_some in Hget as [Hin _].
  apply list_elem_of_In in Hin.
  have Hall : Forall (live (heap w)) (snd <$> rows (behavior w) (compared w)).
  { apply check_roots_exact. destruct w as [mode changed history]. by destruct mode,changed. }
  apply (proj1 (Forall_forall _ _) Hall). apply list_elem_of_In. change (List.In (snd (name,value)) (List.map snd (rows (behavior w) (compared w)))).
  apply List.in_map. by apply list_elem_of_In.
Qed.

Definition available w (answer : api_result (option nat) nat) :=
  match answer with
  | Returned (Some x) | Raised x => live (heap w) x
  | Returned None => True
  end.

Lemma key_available k w : available w (Returned (find_key k w)).
Proof. destruct (find_key k w) as [x|] eqn:H; last done. by apply (key_live k w). Qed.

Lemma compare_live key w :
  let answer := compare_key key w in available answer.2 answer.1.
Proof.
  rewrite /compare_key. destruct (bool_decide _); last apply key_available.
  destruct (behavior w); try apply key_available; try done.
  apply (rooted_at (after_compare key w) lookup_error).
  rewrite /reserved !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton. by auto 10.
Qed.

Lemma gone_dead w :
  gone (behavior w) (compared w) = true -> ~live (heap w) early.
Proof. rewrite /heap. intros -> [d Hd]. by rewrite /object_at lookup_insert_eq in Hd. Qed.

Lemma early_live w :
  gone (behavior w) (compared w) = false -> live (heap w) early.
Proof. rewrite /heap. intros ->. exists plain. apply attached. Qed.

Theorem stale_output {A} (address : scene -> nat -> A) mode out after :
  mode = Remove \/ mode = Throw ->
  run (as_operations model) (task mode) (initial mode) out after ->
  (exists w, writes out !! 1 = Some (Some (w,early)) /\ live (heap w) early) /\
  ~accessible (λ w, live (heap w)) address after out.
Proof.
  intros Hmode Hrun. destruct (published_early _ _ _ Hrun) as (w & Hwrite & Hlive).
  destruct (outcome _ _ _ Hrun) as [_ ->]. split.
  - exists w. split; first done. by apply early_live.
  - intros H. apply (gone_dead (finished mode)); first by destruct Hmode as [-> | ->].
    exact (proj1 (usable_word _ address _ _ _ _ _ H Hwrite)).
Qed.

Lemma retained_outputs mode :
  mode <> Remove -> mode <> Throw ->
  accessible (λ w, live (heap w)) (λ _ x,x) (finished mode)
    (execute model (task mode) (initial mode)).1.
Proof.
  intros Hremove Hthrow. destruct mode; try done;
    unfold accessible; repeat constructor; try done; by apply check_live_exact.
Qed.
