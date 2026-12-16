From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Objects
  CheckGraph Attributes Methods GraphEdit MapResult PathConversion PathLookup.

(* A receiver with a shadowing instance attribute. The initial getter
   is on its parent. Binding that getter replaces the child's class
   attribute before it returns the callable or raises. *)
Definition receiver := 4.
Definition shadow := 5.
Definition original := 6.
Definition replacement := 7.
Definition captured := 8.
Definition current := 9.
Definition disabled := 10.
Definition wrong := 11.
Definition escaped_text := 12.
Definition escaped_bytes := 13.
Definition nul_text := 14.
Definition nul_bytes := 15.
Definition invalid_text := 16.
Definition new_text := 17.
Definition new_bytes := 18.
Definition lookup_error := 19.
Definition body_error := 20.
Definition type_error := 21.
Definition value_error := 22.
Definition codec_error := 23.
Definition single_args := 24.
Definition pair_args := 25.
Definition triple_args := 26.
Definition system_error := 27.

Inductive mode :=
  | StringResult | BytesResult | TextZero | BytesZero | CannotEncode
  | GetterError | BodyError | Invalid | Disabled | Missing.
Inductive event :=
  | Bind (descriptor : nat)
  | Invoke (function : nat)
  | Release (value : nat) (err : option nat)
  | Report (why : problem) (old : option nat)
  | Transcode (kind : path_kind).
Record scene := Scene { policy : mode; swapped : bool; history : list event }.
Definition start k := Scene k false [].
Definition emit w evt := Scene (policy w)
  (match evt with Bind d => Nat.eqb d original || swapped w | _ => swapped w end)
  (history w ++ [evt]).

Definition cell cls k : object_record nat := ObjectRecord cls k ∅ [].
Definition base_class := cell 0 (ClassBases []).
Definition source_class (changed : bool) :=
  let base := cell 0 (ClassBases [3]) in
  if changed then put_attribute base path_name replacement else base.
Definition selected k :=
  match k with Missing => None | Disabled => Some disabled | _ => Some original end.
Definition parent value :=
  match value with
  | None => base_class
  | Some d => put_attribute base_class path_name d
  end.
Definition constants := [receiver; shadow; original; replacement; captured; current; disabled;
  wrong; escaped_text; escaped_bytes; nul_text; nul_bytes; invalid_text; new_text; new_bytes;
  lookup_error; body_error; type_error; value_error; codec_error;
  single_args; pair_args; triple_args; system_error].

Definition reserved : object_heap nat :=
  <[single_args := Some (cell 1 (TupleItems [receiver]))]>
  (<[pair_args := Some (cell 1 (TupleItems [receiver;receiver]))]>
  (<[triple_args := Some (cell 1 (TupleItems [receiver;receiver;nul_text]))]>
  (<[receiver := Some (put_attribute (cell 2 Ordinary) path_name shadow)]>
  (<[0 := Some base_class]> (<[1 := Some base_class]>
     (gset_to_gmap (Some (cell 1 Ordinary)) (list_to_set constants : gset nat))))))).
Definition snapshot base changed : object_heap nat :=
  <[2 := Some (source_class changed)]> (<[3 := Some (parent base)]> reserved).
Definition heap w := snapshot (selected (policy w)) (swapped w).

Lemma possibilities k :
  selected k = Some original \/ selected k = Some disabled \/ selected k = None.
Proof. by destruct k; auto. Qed.

Lemma closed w : heap_closed (heap w).
Proof.
  apply check_closed_exact. rewrite /heap.
  destruct (possibilities (policy w)) as [-> | [-> | ->]]; by destruct (swapped w); vm_compute.
Qed.
Lemma constant_live w x : x ∈ constants -> live (heap w) x.
Proof.
  have Hall : Forall (live (heap w)) constants.
  { apply check_roots_exact. rewrite /heap.
    destruct (possibilities (policy w)) as [-> | [-> | ->]]; by destruct (swapped w); vm_compute. }
  exact (proj1 (Forall_forall _ _) Hall x).
Qed.

Lemma replace_method base changed :
  graph_edit (snapshot base changed) (snapshot base true).
Proof.
  destruct changed; first apply SameGraph.
  have Hset : <[2 := Some (put_attribute (source_class false) path_name replacement)]>
      (snapshot base false) = snapshot base true.
  { by rewrite /snapshot insert_insert_eq. }
  rewrite -Hset. apply PutField.
  - by rewrite /object_at /snapshot lookup_insert_eq.
  - by apply check_live_exact; destruct base; vm_compute.
Qed.
Lemma emitted w evt : graph_edit (heap w) (heap (emit w evt)).
Proof.
  rewrite /heap /emit /=. destruct evt; try apply SameGraph.
  destruct (Nat.eqb _ _); [apply replace_method|apply SameGraph].
Qed.

Definition get_result d w : api_result nat nat :=
  if Nat.eqb d original then
    match policy w with GetterError => Raised lookup_error | _ => Returned captured end
  else Returned current.
Definition body_result f w : api_result nat nat :=
  if Nat.eqb f captured then
    match policy w with
    | BodyError => Raised body_error
    | Invalid => Returned wrong
    | BytesResult => Returned escaped_bytes
    | TextZero => Returned nul_text
    | BytesZero => Returned nul_bytes
    | CannotEncode => Returned invalid_text
    | _ => Returned escaped_text
    end
  else Returned new_text.
Definition diagnostic why :=
  match why with EmbeddedNUL _ => value_error | _ => type_error end.

Definition attrs : attribute_model scene nat unit nat := {|
  graph := heap;
  ancestors := λ _ cls, match cls with 2 => [3] | _ => [] end;
  descriptor := λ _ d, DescriptorSlots (if Nat.eqb d disabled then None else Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ d _ w out after, out = get_result d w /\ after = emit w (Bind d);
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.
Definition absent d := Nat.eqb d disabled.
Definition resolve := find_special attrs path_name.
Lemma read_receiver w :
  resolve w receiver = if swapped w then Some replacement else selected (policy w).
Proof.
  rewrite /resolve /find_special /attrs /= /heap.
  destruct (possibilities (policy w)) as [-> | [-> | ->]]; by destruct (swapped w); vm_compute.
Qed.

Definition fetch d w :=
  if absent d then (Returned None,w)
  else (map_result (usable absent) (get_result d w),emit w (Bind d)).
Definition body f w := (body_result f w,emit w (Invoke f)).
Definition report why old w := (diagnostic why,emit w (Report why old)).
Definition free x err w := emit w (Release x err).

Lemma fetch_exact d x w :
  effect_at (capture attrs absent d x) w (fetch d w).1 (fetch d w).2.
Proof.
  rewrite /fetch /capture /absent. destruct (Nat.eqb d disabled) eqn:Hd.
  - apply Nat.eqb_eq in Hd. subst d.
    apply (map_at (usable absent) (descriptor_value attrs disabled x) w (Returned disabled) w). intros out after. done.
  - apply (map_at (usable absent) (descriptor_value attrs d x) w (get_result d w) (emit w (Bind d))). intros out after. by rewrite /descriptor_value /attrs /= Hd.
Qed.
