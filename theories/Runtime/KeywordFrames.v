From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Text Objects Tracing CheckGraph TupleView
  ParseKeywords KeywordCode KeywordEvaluate KeywordFinalizer.

(* The mutable dictionary is the only record with an edge to predicate.
   The exporter also remains live through the input tuple. *)
Definition name_id (k : option text) :=
  if bool_decide (k = Some x_name) then 8 else
  if bool_decide (k = Some z_name) then 9 else
  if bool_decide (k = Some extra_name) then 10 else 11.
Definition table how current :=
  ObjectRecord 0 Ordinary ∅
    (flat_map (λ p, [name_id p.1;p.2]) (entries how current)).
Definition plain : object_record nat := ObjectRecord 0 Ordinary ∅ [].

Definition pool : object_heap nat :=
  <[tuple := Some (ObjectRecord 0 (TupleItems [exporter]) ∅ [])]>
  (<[exporter := Some plain]>
  (<[predicate := Some plain]>
  (<[replacement := Some plain]>
  (<[type_error := Some plain]>
  (<[comparison_error := Some plain]>
  (<[8 := Some plain]>
  (<[9 := Some plain]>
  (<[10 := Some plain]>
  (<[11 := Some plain]>
  (<[0 := Some (ObjectRecord 0 (ClassBases []) ∅ [])]> ∅)))))))))).
Definition image how current := <[dictionary := Some (table how current)]> pool.
Definition heap w :=
  let base := image (mode w) (stage w) in
  match stage w with Finalized => <[predicate := None]> base | _ => base end.

(* These roots belong to the caller and to the reserved names, values and
   exceptions. There is no permanent root for the predicate or exporter. *)
Definition fixed : gmultiset nat :=
  {[+ tuple +]} ⊎ {[+ dictionary +]} ⊎ {[+ replacement +]} ⊎
  {[+ type_error +]} ⊎ {[+ comparison_error +]} ⊎
  {[+ 8 +]} ⊎ {[+ 9 +]} ⊎ {[+ 10 +]} ⊎ {[+ 11 +]}.

Lemma absent : predicate ∉ fixed.
Proof.
  rewrite /fixed !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  unfold predicate,tuple,dictionary,replacement,type_error,comparison_error. naive_solver.
Qed.

Lemma closed_image how current : heap_closed (image how current).
Proof. apply check_closed_exact. by destruct how,current; vm_compute. Qed.
Lemma closed w : heap_closed (heap w).
Proof. apply check_closed_exact. destruct w as [how current log]. by destruct how,current; vm_compute. Qed.

Lemma rooted_at w : rooted (heap w) fixed.
Proof.
  intros x. rewrite /fixed !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  destruct w as [how current log].
  intros [[[[[[[[-> | ->] | ->] | ->] | ->] | ->] | ->] | ->] | ->];
    apply check_live_exact; by destruct how,current; vm_compute.
Qed.

Lemma table_at how current :
  object_at (image how current) dictionary (table how current).
Proof. by rewrite /object_at /image lookup_insert_eq. Qed.
Lemma before_retirement how : object_at (image how Finalized) predicate plain.
Proof. by rewrite /object_at /image lookup_insert_ne. Qed.
Lemma exporter_live w : live (heap w) exporter.
Proof. apply check_live_exact. destruct w as [how current log]. by destruct current; vm_compute. Qed.
Lemma type_error_live w : live (heap w) type_error.
Proof. apply check_live_exact. destruct w as [how current log]. by destruct current; vm_compute. Qed.
Lemma subject_dead how : ~live (heap (finished how)) predicate.
Proof. intros [d H]. by rewrite /object_at /heap /= lookup_insert_eq in H. Qed.

Lemma tuple_exporter w : read_tuple (heap w) tuple = Some [exporter].
Proof. destruct w as [how current log]. by destruct current; vm_compute. Qed.
Lemma classify_lookup key w :
  lookup key w = (Raised comparison_error,note Compare (note (LookupKey key) w)) \/
  lookup key w = (Returned (take_named key (rows w)).1,note (LookupKey key) w).
Proof.
  destruct w as [how current log]. rewrite /lookup /=.
  destruct how,current; try by right. by destruct (bool_decide _); auto.
Qed.

Lemma row_live key w x :
  (take_named key (rows w)).1 = Some x -> live (heap w) x.
Proof.
  destruct w as [how current log]. destruct how,current; rewrite /rows /=;
    repeat match goal with
    | |- context [decide ?P] => destruct (decide P)
    end; intros H; try discriminate; injection H as <-; apply check_live_exact; done.
Qed.

Lemma comparison_live w : live (heap w) comparison_error.
Proof. apply check_live_exact. destruct w as [how current log]. by destruct current; vm_compute. Qed.
