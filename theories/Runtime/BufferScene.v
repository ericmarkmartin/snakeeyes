From Stdlib Require Import ZArith String List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Text Objects Attributes CheckGraph
  GraphEdit BufferSpelling BufferExports BufferAccess.
Require SnakeEyes.Runtime.Metadata.
Local Open Scope nat_scope.

(* A single exported source. The proxy retains the receiver. Its slot
   forwards notification to whichever release method is installed on
   the receiver's class at the time of release. *)
Definition source := 8.
Definition proxy := 9.
Definition old_release := 10.
Definition new_release := 11.
Definition saved := 12.
Definition updated := 13.
Definition thirty_seven := 14.
Definition provisional := 15.
Definition acquisition_error := 16.
Definition type_error := 17.
Definition allocation_error := 18.
Definition worker_error := 19.
Definition syntax_error := 20.
Definition value_error := 21.
Definition release_error := 22.

Inductive mode := Good | Refused | OutOfMemory | Malformed | Partial | HelperFailed.
Inductive event :=
| Request
| Acquired
| Refusal
| Copied
| AllocationFailed
| Built
| BadLiteral
| Helper
| Dropped (x : nat) (err : option nat)
| Invalid (spelling : text) (old : option nat)
| Notify (hook : option nat) (prefix : text) (err : option nat)
| Unraisable (e : nat)
| Closed.

Record scene := Scene {
  policy : mode;
  opened : bool;
  mutated : bool;
  rebound : bool;
  history : list event
}.

Definition start k := Scene k false false false [].
Definition emit w evt :=
  let active := match evt with Acquired => true | Closed => false | _ => opened w end in
  let revised := match evt with Helper => true | _ => mutated w end in
  let edited := match evt with
    | Dropped x _ => Nat.eqb x provisional || rebound w
    | _ => rebound w end in
  Scene (policy w) active revised edited (history w ++ [evt]).

Definition letters m (revised : bool) : text :=
  match m with
  | Malformed => [255%Z]
  | Partial => (if revised then changed else large) ++ hidden
  | HelperFailed => if revised then changed else large
  | _ => [48%Z;51%Z;55%Z]
  end.
Definition visible w := letters (policy w) (mutated w).
Definition extent m := character_count (letters m false).
Definition record m :=
  Issued tt proxy (byte_buffer tt (extent m) false 0).
Definition descriptor w := record (policy w).
Definition table w : gmap unit (export_view nat unit) :=
  if opened w then {[tt := registration (descriptor w)]} else ∅.

Lemma letters_bytes m b : octets (letters m b).
Proof.
  destruct m,b; cbn [letters]; try apply large_bytes; try apply BufferSpelling.changed_bytes.
  all: try (apply Forall_app; split; [first [apply large_bytes|apply BufferSpelling.changed_bytes]
    |apply hidden_bytes]).
  all: repeat constructor; lia.
Qed.

Lemma same_extent m b : character_count (letters m b) = extent m.
Proof.
  destruct m,b; try reflexivity.
  all: rewrite /extent /character_count /letters ?length_app changed_length; done.
Qed.

Lemma descriptor_valid m : satisfies 0 (contents (record m)).
Proof.
  apply byte_layout; last done. apply Nat2Z.is_nonneg.
Qed.

Definition release_name := Metadata.ascii "__release_buffer__"%string.
Definition selected (b : bool) := if b then new_release else old_release.
Definition cell cls k : object_record nat := ObjectRecord cls k ∅ [].
Definition meta := cell 0 (ClassBases []).
Definition source_class b := put_attribute meta release_name (selected b).
Definition reserved : object_heap nat :=
  <[source := Some (cell 1 Ordinary)]>
  (<[proxy := Some (ObjectRecord 2 Ordinary ∅ [source])]>
  (<[thirty_seven := Some (cell 5 Ordinary)]>
  (<[provisional := Some (cell 6 Ordinary)]>
  (gset_to_gmap (Some meta) ({[0;2;3;4;5;6;7]} : gset nat) ∪
   gset_to_gmap (Some (cell 3 Ordinary)) ({[old_release;new_release]} : gset nat) ∪
   gset_to_gmap (Some (cell 4 Ordinary)) ({[saved;updated]} : gset nat) ∪
   gset_to_gmap (Some (cell 7 Ordinary)) ({[acquisition_error;type_error;allocation_error;
     worker_error;syntax_error;value_error;release_error]} : gset nat))))).
Definition snapshot b : object_heap nat := <[1 := Some (source_class b)]> reserved.
Definition heap w := snapshot (rebound w).
Definition lookup w := class_field (heap w) (λ _,[]) source release_name.

Lemma release_selected w : lookup w = Some (selected (rebound w)).
Proof. unfold lookup, heap. by destruct (rebound w); vm_compute. Qed.

Lemma scene_closed w : heap_closed (heap w).
Proof. apply check_closed_exact. unfold heap. by destruct (rebound w); vm_compute. Qed.

Definition constants := [source;proxy;old_release;new_release;saved;updated;thirty_seven;
  provisional;acquisition_error;type_error;allocation_error;worker_error;syntax_error;
  value_error;release_error].

Lemma constant_live w x : x ∈ constants -> live (heap w) x.
Proof.
  have H : Forall (live (heap w)) constants.
  { apply check_roots_exact. unfold heap. by destruct (rebound w); vm_compute. }
  exact (proj1 (Forall_forall _ _) H x).
Qed.

Lemma change_release b : graph_edit (snapshot b) (snapshot true).
Proof.
  have He : <[1 := Some (put_attribute (source_class b) release_name new_release)]>
    (snapshot b) = snapshot true.
  { rewrite /snapshot insert_insert_eq /source_class /put_attribute /= insert_insert_eq. done. }
  rewrite -He. apply PutField.
  - by rewrite /object_at /snapshot lookup_insert_eq.
  - by apply check_live_exact; destruct b; vm_compute.
Qed.

Lemma emitted_edit w evt : graph_edit (heap w) (heap (emit w evt)).
Proof.
  destruct evt; try apply SameGraph. unfold heap. cbn [emit rebound].
  destruct (Nat.eqb x provisional); [apply change_release|apply SameGraph].
Qed.

Definition notify w err :=
  emit w (Notify (lookup w) (firstn 8 (visible w)) err).

Definition released w err :=
  let mid := notify w err in
  match policy w with
  | Good | Malformed => emit mid (Unraisable release_error)
  | _ => mid
  end.

Definition finish w err := emit (released w err) Closed.
Lemma final_table w err : table (finish w err) = ∅.
Proof. reflexivity. Qed.

Lemma finish_edit w err : graph_edit (heap w) (heap (finish w err)).
Proof. unfold finish, released. destruct (policy w); apply SameGraph. Qed.
