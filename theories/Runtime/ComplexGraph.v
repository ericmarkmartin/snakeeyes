From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult Objects
  Attributes CheckGraph GraphEdit Methods CheckedMethod Floating ResultCheck ComplexMethods.
Require SnakeEyes.Runtime.Metadata.

Definition receiver := 6%nat.
Definition original := 7%nat.
Definition replacement := 8%nat.
Definition shadow := 9%nat.
Definition floats := 10%nat.
Definition captured := 11%nat.
Definition updated := 12%nat.
Definition subclass := 13%nat.
Definition exact_value := 14%nat.
Definition wrong := 15%nat.
Definition lookup_error := 16%nat.
Definition body_error := 17%nat.
Definition type_error := 18%nat.
Definition warning_error := 19%nat.
Definition float_error := 20%nat.
Definition stale_warning := 21%nat.

Inductive symbol := MinusOne | Two | Four | Seven | Zero | Least | Greatest.
Definition provisional := (MinusOne,Two).
Definition final_pair := (Four,Seven).
Definition payload x :=
  if Nat.eqb x subclass then Some provisional else
  if Nat.eqb x exact_value then Some final_pair else None.

Inductive mode :=
  | OrdinaryCall | GetterError | BodyError | Invalid | Promote | Real | RealError.
Inductive event :=
  | Bind (descriptor : nat)
  | Invoke (function : nat)
  | Unbind (function : nat) (err : option nat)
  | Warn (selected : option nat)
  | Reject (tmp : nat)
  | Release (tmp : nat) (err : option nat)
  | Clear (old : nat) (next : option nat)
  | AsDouble (obj : nat).
Record scene := Scene { policy : mode; replaced : bool; history : list event }.
Definition start k := Scene k false [].
Definition has_method k := match k with Real | RealError => false | _ => true end.

(* On a normal call the captured object's finalizer changes the
   class. A failed body can retain the callable via its traceback,
   so that branch only records a release. The fallback callback
   installs the same class attribute before returning or raising. *)
Definition writes_class evt :=
  match evt with
  | Unbind f None => Nat.eqb f captured
  | Clear e _ => Nat.eqb e body_error
  | AsDouble x => Nat.eqb x receiver
  | _ => false
  end.
Definition emit w evt :=
  Scene (policy w) (if writes_class evt then true else replaced w) (history w ++ [evt]).

Definition float_name := Metadata.ascii "__float__"%string.
Definition cell cls k : object_record nat := ObjectRecord cls k ∅ [].
Definition empty_class := cell 0 (ClassBases []).
Definition source_class (swapped : bool) :=
  let base := cell 0 (ClassBases [3]) in
  if swapped then put_attribute base complex_name replacement else base.
Definition parent (enabled : bool) :=
  let base := put_attribute empty_class float_name floats in
  if enabled then put_attribute base complex_name original else base.
Definition strict_class := put_attribute (cell 0 (ClassBases [4])) complex_name original.
Definition reserved : object_heap nat :=
  <[receiver := Some (put_attribute (cell 2 Ordinary) complex_name shadow)]>
  (<[subclass := Some (cell 5 Ordinary)]>
  (<[exact_value := Some (cell 4 Ordinary)]>
  (<[5 := Some strict_class]>
    (gset_to_gmap (Some empty_class) ({[0;1;4]} : gset nat) ∪
     gset_to_gmap (Some (cell 1 Ordinary)) ({[original;replacement;shadow;floats;
       captured;updated;wrong;lookup_error;body_error;type_error;warning_error;
       float_error;stale_warning]} : gset nat))))).
Definition snapshot enabled swapped : object_heap nat :=
  <[2 := Some (source_class swapped)]> (<[3 := Some (parent enabled)]> reserved).
Definition heap w := snapshot (has_method (policy w)) (replaced w).

Lemma snapshot_closed w : heap_closed (heap w).
Proof.
  apply check_closed_exact. unfold heap.
  by destruct (has_method (policy w)),(replaced w); vm_compute.
Qed.
Definition constants := [receiver;original;replacement;shadow;floats;captured;updated;
  subclass;exact_value;wrong;lookup_error;body_error;type_error;warning_error;
  float_error;stale_warning].
Lemma constants_live w x : x ∈ constants -> live (heap w) x.
Proof.
  have H : Forall (live (heap w)) constants.
  { apply check_roots_exact. unfold heap.
    by destruct (has_method (policy w)),(replaced w); vm_compute. }
  exact (proj1 (Forall_forall _ _) H x).
Qed.

Lemma replace_method enabled swapped :
  graph_edit (snapshot enabled swapped) (snapshot enabled true).
Proof.
  destruct swapped; first apply SameGraph.
  have Hset : <[2 := Some (put_attribute (source_class false) complex_name replacement)]>
      (snapshot enabled false) = snapshot enabled true.
  { by rewrite /snapshot insert_insert_eq. }
  rewrite -Hset. apply PutField.
  - by rewrite /object_at /snapshot lookup_insert_eq.
  - by apply check_live_exact; destruct enabled; vm_compute.
Qed.
Lemma emitted_edit w evt : graph_edit (heap w) (heap (emit w evt)).
Proof.
  rewrite /heap /emit /=. destruct (writes_class evt); [apply replace_method|apply SameGraph].
Qed.

Definition get_result d w : api_result nat nat :=
  if Nat.eqb d original then
    match policy w with GetterError => Raised lookup_error | _ => Returned captured end
  else Returned updated.
Definition call_result f w : api_result nat nat :=
  if Nat.eqb f captured then
    match policy w with
    | BodyError => Raised body_error | Invalid => Returned wrong
    | _ => Returned subclass end
  else Returned exact_value.
Definition float_result x w : api_result symbol nat :=
  if Nat.eqb x receiver then
    match policy w with RealError => Raised float_error | _ => Returned MinusOne end
  else Raised type_error.

Definition attrs : attribute_model scene nat unit nat := {|
  graph := heap;
  ancestors := λ _ cls, match cls with 2 => [3] | 5 => [4] | _ => [] end;
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ d _ w out after, out = get_result d w /\ after = emit w (Bind d);
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.
Definition calls : method_model scene nat unit nat := {|
  method_attrs := attrs;
  direct_plan := λ _ _ _, None;
  call_function := λ f args w out after,
    args = [] /\ out = call_result f w /\ after = emit w (Invoke f);
  drop_target := λ t err w after, after = emit w (Unbind (method_function t) err)
|}.
Definition floating : floating_model scene nat nat symbol := {|
  minus_one := MinusOne; positive_zero := Zero;
  bound := λ k, match k with MinNormal => Least | MaxFinite => Greatest end;
  float_payload := λ _ _, None;
  complex_payload := λ _ x, payload x;
  integer_payload := λ _ _, None;
  truncate := λ _, None;
  convert_float := λ x w out after, out = float_result x w /\ after = emit w (AsDouble x);
  convert_long := λ _ _ _ _, False;
  try_complex := λ _ _ _ _, False;
  construct := λ _ _ _ _, False;
  parse := λ _ _ _ _, False;
  get_info := λ _ _ _, False;
  info_fields := λ _ _ _ _, False
|}.

Definition resolve := find_special attrs complex_name.
Definition warn_result x w : api_result unit nat :=
  if bool_decide (resolve w x = Some replacement) then
    match policy w with Promote => Raised warning_error | _ => Returned tt end
  else Raised stale_warning.
Definition profile : complex_methods scene nat unit nat symbol := {|
  numbers := floating;
  methods := calls;
  exact_complex := λ _ x, Nat.eqb x exact_value;
  warn_complex := λ x _ w out after,
    out = warn_result x w /\ after = emit w (Warn (resolve w x));
  invalid_complex := λ _ tmp w e after, e = type_error /\ after = emit w (Reject tmp);
  release_complex := λ tmp err w after, after = emit w (Release tmp err)
|}.

Lemma exact_ok : exact_payload (checks profile).
Proof.
  intros w x He. change (Nat.eqb x exact_value = true) in He. by apply Nat.eqb_eq in He as ->.
Qed.
Lemma warning_ok : after_warning (checks profile).
Proof. by intros x tmp w after Hp _. Qed.

Lemma visible w :
  field_at (heap w) receiver complex_name = Some shadow /\
  resolve w receiver = if replaced w then Some replacement
                       else if has_method (policy w) then Some original else None.
Proof.
  rewrite /resolve /find_special /attrs /= /heap.
  by destruct (has_method (policy w)),(replaced w); vm_compute.
Qed.
Lemma float_visible w : find_special attrs float_name w receiver = Some floats.
Proof.
  rewrite /find_special /attrs /= /heap.
  by destruct (has_method (policy w)),(replaced w); vm_compute.
Qed.
Lemma direct_override w : resolve w subclass = Some original.
Proof.
  rewrite /resolve /find_special /attrs /= /heap.
  by destruct (has_method (policy w)),(replaced w); vm_compute.
Qed.
