From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes CheckGraph GraphEdit Methods
  MethodIndex DirectMethod Result Effects.
Require SnakeEyes.Runtime.Metadata.

(* A finite graph for a Python-defined __float__. The first method is
   inherited, despite an unrelated callable in the instance dictionary.
   The warning installs an override directly on the dynamic class. *)
Definition float_name := Metadata.ascii "__float__"%string.
Definition source := 8%nat.
Definition strict := 9%nat.
Definition invalid := 10%nat.
Definition original := 11%nat.
Definition replacement := 12%nat.
Definition by_index := 13%nat.
Definition shadow := 14%nat.
Definition small := 15%nat.
Definition huge := 16%nat.
Definition negative := 17%nat.
Definition oversized := 18%nat.
Definition type_error := 19%nat.
Definition warning_error := 20%nat.
Definition body_error := 21%nat.
Definition nested_error := 22%nat.
Definition overflow := 23%nat.

(* The symbols stand for opaque double values. Reboxing can use a
   reserved identity, but must supply an independent reference. *)
Inductive atom := MinusOne | Seven | Zero | Least | Greatest.
Definition box_id d := match d with
  | MinusOne => 24%nat | Seven => 25%nat | Zero => 26%nat
  | Least => 27%nat | Greatest => 28%nat end.
Definition payload (x : nat) := match x with
  | 9 | 24 => Some MinusOne | 25 => Some Seven | 26 => Some Zero
  | 27 => Some Least | 28 => Some Greatest | _ => None end.
Definition integer (x : nat) :=
  if Nat.eqb x negative then Some (-1)%Z else
  if Nat.eqb x oversized then Some (2^4096)%Z else None.

Inductive mode := Reenter | Promote | BadReturn | BadBody | NestedFailure.
Inductive event :=
  | Invoke (fn receiver : nat)
  | Warning
  | Release (obj : nat) (err : option nat)
  | Box (value : atom)
  | ToDouble (number : option Z).
Record scene := Scene {
  policy : mode;
  replaced : bool;
  history : list event
}.
Definition start m := Scene m false [].
Definition emit w evt :=
  Scene (policy w) (match evt with Warning => true | _ => replaced w end)
    (history w ++ [evt]).

Definition cell cls k : object_record nat := ObjectRecord cls k ∅ [].
Definition empty_class := cell 0 (ClassBases []).
Definition source_class (swapped : bool) :=
  let r := cell 0 (ClassBases [3]) in
  if swapped then put_attribute r float_name replacement else r.
Definition source_parent := put_attribute
  (put_attribute empty_class float_name original) index_name by_index.
Definition strict_class :=
  put_attribute (cell 0 (ClassBases [4])) float_name replacement.
Definition index_class := put_attribute empty_class index_name by_index.
Definition reserved : object_heap nat :=
  <[source := Some (put_attribute (cell 2 Ordinary) float_name shadow)]>
  (<[strict := Some (cell 5 Ordinary)]>
  (<[3 := Some source_parent]> (<[5 := Some strict_class]> (<[6 := Some index_class]>
  (gset_to_gmap (Some empty_class) ({[0;1;4;7]} : gset nat) ∪
   gset_to_gmap (Some (cell 1 Ordinary))
     ({[invalid;original;replacement;by_index;shadow;type_error;warning_error;body_error;
        nested_error;overflow]} : gset nat) ∪
   gset_to_gmap (Some (cell 6 Ordinary)) ({[small;huge]} : gset nat) ∪
   gset_to_gmap (Some (cell 7 Ordinary)) ({[negative;oversized]} : gset nat) ∪
   gset_to_gmap (Some (cell 4 Ordinary))
     ({[box_id MinusOne;box_id Seven;box_id Zero;box_id Least;box_id Greatest]} : gset nat)))))).
Definition snapshot swapped : object_heap nat := <[2 := Some (source_class swapped)]> reserved.
Definition heap w := snapshot (replaced w).

Lemma snapshot_closed w : heap_closed (heap w).
Proof. apply check_closed_exact. unfold heap. by destruct (replaced w); vm_compute. Qed.

Definition constant_objects := [source;strict;invalid;original;replacement;by_index;shadow;
  small;huge;negative;oversized;type_error;warning_error;body_error;nested_error;overflow;
  box_id MinusOne;box_id Seven;box_id Zero;box_id Least;box_id Greatest].
Lemma constants_live w x : x ∈ constant_objects -> live (heap w) x.
Proof.
  have H : Forall (live (heap w)) constant_objects.
  { apply check_roots_exact. unfold heap. by destruct (replaced w); vm_compute. }
  exact (proj1 (Forall_forall _ _) H x).
Qed.

Lemma replace_method swapped : graph_edit (snapshot swapped) (snapshot true).
Proof.
  destruct swapped; first apply SameGraph.
  have Hset : <[2 := Some (put_attribute (source_class false) float_name replacement)]>
      (snapshot false) = snapshot true.
  { by rewrite /snapshot insert_insert_eq. }
  rewrite -Hset. apply PutField.
  - by rewrite /object_at /snapshot lookup_insert_eq.
  - by apply check_live_exact; vm_compute.
Qed.

Lemma emitted_edit w evt : graph_edit (heap w) (heap (emit w evt)).
Proof. destruct evt; try apply SameGraph. apply replace_method. Qed.

Definition attrs : attribute_model scene nat unit nat := {|
  graph := heap;
  ancestors := λ _ cls, match cls with 2 => [3] | 5 => [4] | _ => [] end;
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ _ _ _ _ _, False;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition reply f x w : api_result nat nat :=
  if Nat.eqb f original then
    match policy w with
    | BadReturn => Returned invalid | BadBody => Raised body_error
    | _ => Returned strict end
  else if Nat.eqb f replacement then
    match policy w with NestedFailure => Raised nested_error | _ => Returned (box_id Seven) end
  else if Nat.eqb f by_index then
    Returned (if Nat.eqb x small then negative else oversized)
  else Returned (box_id Zero).
Definition methods : method_model scene nat unit nat := {|
  method_attrs := attrs;
  direct_plan := λ _ _ _, Some FunctionDescriptor;
  call_function := λ f args w out after, match args with
    | [x] => out = reply f x w /\ after = emit w (Invoke f x)
    | _ => False end;
  drop_target := λ _ _ w after, after = w
|}.
Lemma direct key : direct_functions methods key.
Proof. by intros w x f H; split. Qed.

Definition lookup_float := find_special attrs float_name.
Definition lookup_index := find_special attrs index_name.

Lemma effective_method w :
  field_at (heap w) source float_name = Some shadow /\
  lookup_float w source = Some (if replaced w then replacement else original) /\
  lookup_index w source = Some by_index.
Proof. by destruct w as [m [] log]; vm_compute. Qed.
Lemma strict_method w : lookup_float w strict = Some replacement.
Proof. by destruct w as [m [] log]; vm_compute. Qed.
Lemma index_method w x :
  x = small \/ x = huge -> lookup_float w x = None /\ lookup_index w x = Some by_index.
Proof. intros [->| ->]; by destruct w as [m [] log]; vm_compute. Qed.
