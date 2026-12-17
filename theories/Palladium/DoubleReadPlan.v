From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Interop NativeExamples.
From SnakeEyes.Palladium Require Import TailService DescriptorPlan SavedGlobalModel
  GetterHeap GetterModel GetterProgram DoubleRead.

Import Reads.

(* The registry is finite but callers are arbitrary. Classifying all
   two-argument requests includes the cases where the caller passes
   itself, the unary native entry, or an unknown object. *)
Lemma read_dispatch_pair f a b w :
  dispatch f [a;b] w =
    if Nat.eqb f 3 then PythonFrame (inr tt)
    else if Nat.eqb f 22 then PythonFrame (inl Pick) else OtherEntry.
Proof. do 25 (destruct f as [|f]; first done). done. Qed.

Lemma receiver_class w x obj :
  object_at (access_heap w) x obj ->
  class_id obj = 0 ∨ (x = 2 ∧ class_id obj = 1) ∨ class_id obj = 18.
Proof.
  rewrite /object_at /access_heap /access_base /reader_aux. intros Hx.
  repeat (rewrite lookup_insert_Some in Hx; destruct Hx as [[Hid [= <-]]|[_ Hx]]).
  all: try (apply lookup_gset_to_gmap_Some in Hx as [_ [= <-]]).
  all: first [by left|by right; left|by right; right].
Qed.

Lemma access_keys w x n key :
  plain_name access_model w x n = Some key ->
  (n = 6 ∧ key = read_key) ∨ (n = 12 ∧ key = target_key).
Proof.
  do 13 (destruct n as [|n]; first (try discriminate; intros [= <-]; naive_solver)).
  discriminate.
Qed.

Lemma access_class_name w x n key d :
  plain_name access_model w x n = Some key ->
  class_field (access_heap w) (λ _, []) x key = Some d ->
  x = 2 ∧ n = 6.
Proof.
  intros Hname. rewrite /class_field.
  destruct (access_heap w !! x) as [[obj|]|] eqn:Hobj; try discriminate.
  destruct (access_keys w x n key Hname) as [[-> ->]|[-> ->]];
    destruct (receiver_class w x obj Hobj) as [H|[[-> H]|H]];
      rewrite H; destruct w; try discriminate; done.
Qed.

(* A class entry is a prerequisite for a descriptor request.
   This inference uses the actual name payload and graph, independent
   of the result of the picker. *)
Lemma accessor_forward w x n f xs :
  access_plan w tt [x;n] = ForwardCall f xs ->
  x = 2 ∧ n = 6 ∧ f = 4 ∧ xs = [14;2;1] ∧ w ≠ Replaced.
Proof.
  intros H. have Hpair : x = 2 ∧ n = 6.
  { rewrite /access_plan /descriptor_plan in H.
    destruct (plain_name access_model w x n) as [key|] eqn:Hname; last discriminate.
    change (read_route_at access_model w x key) with
      (select_read (access_slots w) (class_field (access_heap w) (λ _, []) x key)
        (field_at (access_heap w) x key)) in H.
    destruct (class_field (access_heap w) (λ _, []) x key) as [d|] eqn:Hclass.
    - by eapply access_class_name.
    - unfold select_read in H. by destruct (field_at (access_heap w) x key). }
  destruct Hpair as [-> ->]. destruct w as [abort|]; last discriminate.
  change (@ForwardCall nat nat 4 [14;2;1] = ForwardCall f xs) in H. by inversion H.
Qed.
