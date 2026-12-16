From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes CheckGraph GraphEdit Dispatch
  Methods Result Effects EffectTrace Conversion Integral MethodIndex IndexedInteger
  IndexedResult IntegralMethods TruncMethod NumberLong.

(* One receiver with an override and a provisional result whose class
   may acquire __index__. All identities are reserved for the scenario.
   The class edges, unlike those identities, are changed during calls. *)
Definition receiver := 8%nat.
Definition provisional := 9%nat.
Definition original := 10%nat.
Definition replacement := 11%nat.
Definition captured := 12%nat.
Definition newer := 13%nat.
Definition index_function := 14%nat.
Definition ninety_one := 15%nat.
Definition seventy_two := 16%nat.
Definition type_error := 17%nat.
Definition warning_error := 18%nat.
Definition getter_error := 19%nat.
Definition body_error := 20%nat.
Definition index_error := 21%nat.

Inductive mode := Normal | BadGetter | Promote | BadBody | NotIntegral | BadIndex.
Inductive event :=
  | Bind (descriptor : nat)
  | Warning
  | Invoke (function : nat)
  | Unbind (err : option nat)
  | Index
  | Release (obj : nat) (err : option nat).

Record scene := Scene {
  policy : mode;
  replaced : bool;
  installed : bool;
  history : list event
}.
Definition start m := Scene m false false [].
Definition emit w evt :=
  let swapped := match evt,policy w with
    | Warning, Promote => replaced w
    | Warning, _ => true
    | _,_ => replaced w end in
  let available := match evt,policy w with
    | Unbind _,NotIntegral => installed w
    | Unbind _,_ => true
    | _,_ => installed w end in
  Scene (policy w) swapped available (history w ++ [evt]).

Definition descriptor_id (changed : bool) := if changed then replacement else original.
Definition cell cls k : object_record nat := ObjectRecord cls k ∅ [].
Definition empty_class := cell 0 (ClassBases []).
Definition source_class swapped := put_attribute empty_class trunc_name (descriptor_id swapped).
Definition result_class (enabled : bool) :=
  if enabled then put_attribute empty_class index_name index_function else empty_class.

(* Instance entries are deliberate decoys for implicit lookup. *)
Definition reserved : object_heap nat :=
  <[receiver := Some (put_attribute (cell 2 Ordinary) trunc_name replacement)]>
  (<[provisional := Some (put_attribute (cell 3 Ordinary) index_name replacement)]>
  (gset_to_gmap (Some empty_class) ({[0;1;4;5;6;7]} : gset nat) ∪
   gset_to_gmap (Some (cell 4 Ordinary)) ({[ninety_one;seventy_two]} : gset nat) ∪
   gset_to_gmap (Some (cell 5 Ordinary)) ({[original;replacement]} : gset nat) ∪
   gset_to_gmap (Some (cell 6 Ordinary)) ({[captured;newer;index_function]} : gset nat) ∪
   gset_to_gmap (Some (cell 7 Ordinary))
     ({[type_error;warning_error;getter_error;body_error;index_error]} : gset nat))).
Definition snapshot (swapped enabled : bool) : object_heap nat :=
  <[2 := Some (source_class swapped)]> (<[3 := Some (result_class enabled)]> reserved).
Definition heap w := snapshot (replaced w) (installed w).

Lemma snapshot_closed w : heap_closed (heap w).
Proof.
  apply check_closed_exact. unfold heap.
  by destruct (replaced w), (installed w); vm_compute.
Qed.

Definition constant_objects := [receiver;provisional;original;replacement;captured;newer;
  index_function;ninety_one;seventy_two;type_error;warning_error;getter_error;body_error;index_error].
Lemma constants_live w x : x ∈ constant_objects -> live (heap w) x.
Proof.
  have H : Forall (live (heap w)) constant_objects.
  { apply check_roots_exact. unfold heap. by destruct (replaced w), (installed w); vm_compute. }
  exact (proj1 (Forall_forall _ _) H x).
Qed.

Lemma replace_method swapped enabled :
  graph_edit (snapshot swapped enabled) (snapshot true enabled).
Proof.
  have Hset : <[2 := Some (put_attribute (source_class swapped) trunc_name replacement)]>
      (snapshot swapped enabled) = snapshot true enabled.
  { rewrite /snapshot insert_insert_eq /source_class /put_attribute /= insert_insert_eq. done. }
  rewrite -Hset. apply PutField.
  - by rewrite /object_at /snapshot lookup_insert_eq.
  - by apply check_live_exact; destruct swapped,enabled; vm_compute.
Qed.

Lemma install_index swapped enabled :
  graph_edit (snapshot swapped enabled) (snapshot swapped true).
Proof.
  destruct enabled; first apply SameGraph.
  have Hset : <[3 := Some (put_attribute (result_class false) index_name index_function)]>
      (snapshot swapped false) = snapshot swapped true.
  { rewrite /snapshot insert_insert_ne // insert_insert_eq. }
  rewrite -Hset. apply PutField.
  - by rewrite /object_at /snapshot lookup_insert_ne // lookup_insert_eq.
  - by apply check_live_exact; destruct swapped; vm_compute.
Qed.

Lemma emitted_edit w evt : graph_edit (heap w) (heap (emit w evt)).
Proof.
  destruct evt; [apply SameGraph| |apply SameGraph| |apply SameGraph|apply SameGraph].
  - destruct w as [[] r i log]; [| |apply SameGraph| | |]; exact (replace_method r i).
  - destruct w as [[] r i log]; [| | | |apply SameGraph|]; exact (install_index r i).
Qed.

Definition bind_result w d : api_result nat nat :=
  if Nat.eqb d original then
    match policy w with BadGetter => Raised getter_error | _ => Returned captured end
  else Returned newer.
Definition warning_result w : api_result unit nat :=
  match policy w with Promote => Raised warning_error | _ => Returned tt end.
Definition call_result w f : api_result nat nat :=
  if Nat.eqb f captured then
    match policy w with BadBody => Raised body_error | _ => Returned provisional end
  else Returned seventy_two.
Definition index_result w : api_result nat nat :=
  match policy w with BadIndex => Raised index_error | _ => Returned ninety_one end.
Definition unbind f err w := if Nat.eqb f captured then emit w (Unbind err) else w.

Definition attrs : attribute_model scene nat unit nat := {|
  graph := heap;
  ancestors := λ _ _, [];
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ d _ w out after, out = bind_result w d /\ after = emit w (Bind d);
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

(* The ordinary __index__ path uses an unbound function and one
   argument. LookupSpecial for __trunc__ must still run the getter. *)
Definition methods : method_model scene nat unit nat := {|
  method_attrs := attrs;
  direct_plan := λ _ _ _, Some FunctionDescriptor;
  call_function := λ f args w out after, match args with
    | [] => out = call_result w f /\ after = emit w (Invoke f)
    | _ => out = index_result w /\ after = emit w Index end;
  drop_target := λ t err w after, after = match leading_argument t with
    | Some _ => w
    | None => unbind (method_function t) err w end
|}.

Definition lookup_trunc := find_special attrs trunc_name.
Definition lookup_index := find_special attrs index_name.

Lemma selected_receiver w :
  lookup_trunc w receiver = Some (descriptor_id (replaced w)).
Proof. by destruct w as [m [] [] log]; vm_compute. Qed.
Lemma provisional_index w :
  lookup_index w provisional = if installed w then Some index_function else None.
Proof. by destruct w as [m [] [] log]; vm_compute. Qed.
Lemma receiver_index w : lookup_index w receiver = None.
Proof. by destruct w as [m [] [] log]; vm_compute. Qed.

Definition warning (_ : method_target nat) (w : scene) out after :=
  out = warning_result w /\ after = emit w Warning.
Definition invalid (_ : nat) (w : scene) e after := e = type_error /\ after = w.
Definition release_value x err w after := after = emit w (Release x err).
Definition payload x : option Z :=
  if Nat.eqb x ninety_one then Some 91%Z else if Nat.eqb x seventy_two then Some 72%Z else None.
Definition numbers_for : integral_model scene nat nat := {|
  integer_payload := λ _ x, payload x;
  invoke_index := λ _ _ _ _, False;
  raise_integer := λ _, invalid receiver;
  build_int := λ _ _ _ _, False;
  exact_integer := λ _ x, is_Some (payload x);
  boolean := λ _, receiver
|}.
Definition protocol : index_protocol scene nat nat := {|
  numbers := numbers_for;
  missing_index := invalid;
  invalid_index := invalid;
  warn_subclass := λ _ _ _ _, False;
  release_index := release_value
|}.
Definition engine := through_methods methods protocol.
Definition integer x := bool_decide (is_Some (payload x)).
Definition features w x feature :=
  match feature with
  | ExactInt | HasInt => integer x
  | HasIndex => integer x || bool_decide (is_Some (lookup_index w x))
  | _ => false
  end.

(* The remaining services raise for unsupported inputs. There is no
   selected int slot on a non-exact object in this graph. *)
Definition failure x : effect scene nat nat := reject (invalid x).
Definition profile := IntegralMethods engine features failure invalid
  (λ _ _ _ _, False) invalid.
Definition other := other_input methods profile warning failure.
Definition convert := number_long profile other.
