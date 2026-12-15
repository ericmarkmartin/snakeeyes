From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace Methods
  MethodArithmetic MethodChange Mutation AttributeWrite.

(* Receiver 2 uses descriptor 4 on class 0. Its setter installs
   descriptor 5 and returns temporary 8. The subsequent deleter raises.
   Receiver 13 instead handles writes using its own class's methods. *)
Inductive setter_stage := InitialSetter | SetterResult | ResultReleased | SetterReleased.
Inductive setter_event :=
| InternName (original actual : nat)
| WriteCall (f : nat) (args : list nat)
| WriteReturn (f : nat) (err : option unit)
| WriteRelease (obj : nat) (err : option unit).

Record setter_world := SetterWorld {
  write_stage : setter_stage;
  write_events : list setter_event
}.

Definition initial_setter := SetterWorld InitialSetter [].
Definition writer_key : list Z := [100;101;115;99;114;105;112;116;111;114;95;102;105;101;108;100]%Z.
Definition installed_writer stage := match stage with InitialSetter => 4 | _ => 5 end.
Definition setter_meta := ObjectRecord 1 (ClassBases []) ∅ [].
Definition managed_type stage := put_attribute setter_meta writer_key (installed_writer stage).
Definition writer_type scope set delete := put_attribute
  (put_attribute setter_meta (setter_name scope) set) (deleter_name scope) delete.
Definition descriptor_class := writer_type DescriptorReceiver 6 7.
Definition named_class := writer_type AttributeReceiver 14 15.
Definition writer_obj (cls : nat) := ObjectRecord cls Objects.Ordinary ∅ [].
Definition setter_base stage : object_heap nat :=
  <[0 := Some (managed_type stage)]> (<[1 := Some setter_meta]>
  (<[2 := Some (writer_obj 0)]> (<[3 := Some descriptor_class]>
  (<[4 := match stage with SetterReleased => None | _ => Some (writer_obj 3) end]>
  (<[5 := Some (writer_obj 3)]> (<[12 := Some named_class]> (<[13 := Some (writer_obj 12)]>
    (gset_to_gmap (Some (writer_obj 1)) ({[6;7;9;10;11;14;15;17]} : gset nat))))))))).
Definition setter_graph stage :=
  match stage with
  | InitialSetter => setter_base stage
  | SetterResult => <[8 := Some (writer_obj 1)]> (setter_base stage)
  | _ => <[8 := None]> (setter_base stage)
  end.

Definition setter_attrs : attribute_model setter_world nat unit unit := {|
  graph := λ w, setter_graph (write_stage w);
  ancestors := λ _ _, [];
  descriptor := λ _ _, DescriptorSlots None (Some tt);
  plain_name := λ _ _ k, if Nat.eqb k 10 then Some writer_key else None;
  invoke_get := λ _ _ _ _ _ _, False;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition write_event w ev := SetterWorld (write_stage w) (write_events w ++ [ev]).
Definition writer_call w f args := SetterWorld
  (match f, write_stage w with 6, InitialSetter => SetterResult | _, stage => stage end)
  (write_events w ++ [WriteCall f args]).
Definition writer_drop w obj err := SetterWorld
  (match obj, write_stage w with
   | 8, SetterResult => ResultReleased
   | 4, ResultReleased => SetterReleased
   | _, stage => stage
   end) (write_events w ++ [WriteRelease obj err]).
Definition writer_answer (f : nat) (args : list nat) : api_result nat unit :=
  match f, args with
  | 6, [4;2;2] => Returned 8
  | 14, [13;k;13] | 15, [13;k] => Returned k
  | _, _ => Raised tt
  end.

Definition changing_methods : method_model setter_world nat unit unit := {|
  method_attrs := setter_attrs;
  direct_plan := λ _ _ _, Some FunctionDescriptor;
  call_function := λ f args w out after,
    out = writer_answer f args /\ after = writer_call w f args;
  drop_target := λ t err w after, after = write_event w (WriteReturn (method_function t) err)
|}.

Definition canonical_key (k : nat) := if Nat.eqb k 9 then 10 else k.
Definition normalized_write w k := write_event w (InternName k (canonical_key k)).
Definition changing_writer : write_protocol setter_world nat unit unit := {|
  writer_methods := changing_methods;
  missing_writer := λ _ _ _ _ _, False;
  release_write := λ obj err w after, after = writer_drop w obj err;
  python_setter := λ _, true;
  exact_name := λ k, match k with 9 | 10 => Some writer_key | _ => None end;
  acquire_name := λ k w name after, name = canonical_key k /\ after = normalized_write w k;
  writer_at := λ _ x, if Nat.eqb x 2 then InstanceWriter else PythonWriter;
  other_writer := λ _ _ _ _ _ _, False
|}.

Definition writer_base : write_model setter_world nat unit := {|
  is_unicode := λ _ k, k = 9 \/ k = 10 \/ k = 17;
  is_dictionary := λ _ _, False;
  write_slots := λ _ x slot, match slot with
    | SetAttribute => Nat.eqb x 2 || Nat.eqb x 13
    | _ => false
    end;
  write_effect := λ _ _ _ _ _ _ _, False
|}.
Definition changing_writes := with_attribute_writes changing_writer writer_base.
Definition run_change := write_call changing_writes AttrWrite.

Definition setter_invoked := writer_call (normalized_write initial_setter 9) 6 [4;2;2].
Definition setter_returned := write_event setter_invoked (WriteReturn 6 None).
Definition setter_dropped := writer_drop setter_returned 8 None.
Definition descriptor_dropped := writer_drop setter_dropped 4 None.
Definition setter_complete := writer_drop descriptor_dropped 10 None.
Definition deletion_invoked := writer_call (normalized_write setter_complete 9) 7 [5;2].
Definition deletion_raised := write_event deletion_invoked (WriteReturn 7 (Some tt)).
Definition deletion_dropped := writer_drop deletion_raised 5 (Some tt).
Definition deletion_complete := writer_drop deletion_dropped 10 (Some tt).

Lemma normalized_argument k w n mid :
  intern_argument changing_writer k w n mid <-> n = canonical_key k /\ mid = normalized_write w k.
Proof.
  split; first by intros [_ Hname]. intros [-> ->]. split; last done.
  destruct (decide (k = 9)) as [->|Hk]; first by right; exists writer_key.
  by left; rewrite /canonical_key (proj2 (Nat.eqb_neq _ _) Hk).
Qed.

Lemma changing_exact x k value w out after :
  x = 2 \/ x = 13 ->
  run_change x k value w out after <->
    cleanup (release_write changing_writer) (canonical_key k)
      (write_interned changing_writer (x,value) (canonical_key k))
      (normalized_write w k) out after.
Proof.
  intros Hx. have Hslot : write_slots writer_base w x SetAttribute = true by destruct Hx as [->| ->].
  rewrite /run_change /changing_writes (attribute_write_exact changing_writer _ _ _ _ _ _ _ Hslot).
  apply write_at. by intros; apply normalized_argument.
Qed.

Definition called_writer w f args :=
  write_event (writer_call w f args) (WriteReturn f (pending (writer_answer f args))).

Lemma direct_writer key x args w f :
  find_special setter_attrs key w x = Some f ->
  direct_target changing_methods f x w = Some (Target f (Some x)) ->
  effect_at (writer_method changing_writer key x args) w
    (writer_answer f (x :: args)) (called_writer w f (x :: args)).
Proof.
  intros Hfield Hdirect out after.
  change (invoke_or changing_methods key (missing_writer changing_writer key) x args w out after <->
    out = writer_answer f (x :: args) /\ after = called_writer w f (x :: args)).
  change (find_special (method_attrs changing_methods) key w x = Some f) in Hfield.
  rewrite /invoke_or Hfield (direct_call _ _ _ _ _ _ _ _ Hdirect).
  eapply (cleanup_at _ _ _ _ _ (writer_call w f (x :: args))); by intros.
Qed.

Lemma assignment_method :
  effect_at (python_change changing_writer DescriptorReceiver (Some 2) 4 2)
    (normalized_write initial_setter 9) (Returned tt) setter_dropped.
Proof.
  eapply (chain_success_at _ _ 8 _ setter_returned); last by intros.
  exact (direct_writer (setter_name DescriptorReceiver) 4 [2;2]
    (normalized_write initial_setter 9) 6 (eq_refl _) (eq_refl _)).
Qed.

Lemma assignment_complete :
  effect_at (run_change 2 9 (Some 2)) initial_setter (Returned tt) setter_complete.
Proof.
  intros out after. rewrite (changing_exact _ _ _ _ _ _ (or_introl (eq_refl _))).
  eapply (cleanup_at _ _ _ _ _ descriptor_dropped); last by intros.
  exact (cleanup_at _ (release_write changing_writer) 4 _ _ _ descriptor_dropped
    assignment_method (λ _, iff_refl _)).
Qed.

Lemma deletion_method :
  effect_at (python_change changing_writer DescriptorReceiver None 5 2)
    (normalized_write setter_complete 9) (Raised tt) deletion_raised.
Proof.
  apply chain_error_at.
  exact (direct_writer (deleter_name DescriptorReceiver) 5 [2]
    (normalized_write setter_complete 9) 7 (eq_refl _) (eq_refl _)).
Qed.

Lemma deletion_complete_error :
  effect_at (run_change 2 9 None) setter_complete (Raised tt) deletion_complete.
Proof.
  intros out after. rewrite (changing_exact _ _ _ _ _ _ (or_introl (eq_refl _))).
  eapply (cleanup_at _ _ _ _ _ deletion_dropped); last by intros.
  exact (cleanup_at _ (release_write changing_writer) 5 _ _ _ deletion_dropped
    deletion_method (λ _, iff_refl _)).
Qed.

(* The method returns the interned key. Even in this aliasing case
   the result and the acquired key each have their own release. *)
Definition name_returned k f args :=
  called_writer (normalized_write initial_setter k) f (13 :: canonical_key k :: args).
Definition name_discarded k f args := writer_drop (name_returned k f args) (canonical_key k) None.
Definition name_complete k f args := writer_drop (name_discarded k f args) (canonical_key k) None.

Lemma named_assignment k :
  effect_at (run_change 13 k (Some 13)) initial_setter (Returned tt) (name_complete k 14 [13]).
Proof.
  intros out after. rewrite (changing_exact _ _ _ _ _ _ (or_intror (eq_refl _))).
  eapply (cleanup_at _ _ _ _ _ (name_discarded k 14 [13])); last by intros.
  change (effect_at (python_change changing_writer AttributeReceiver (Some 13) 13
    (canonical_key k)) (normalized_write initial_setter k) (Returned tt) (name_discarded k 14 [13])).
  eapply (chain_success_at _ _ (canonical_key k) _ (name_returned k 14 [13])); last by intros.
  exact (direct_writer (setter_name AttributeReceiver) 13 [canonical_key k;13]
    (normalized_write initial_setter k) 14 (eq_refl _) (eq_refl _)).
Qed.

Lemma named_deletion k :
  effect_at (run_change 13 k None) initial_setter (Returned tt) (name_complete k 15 []).
Proof.
  intros out after. rewrite (changing_exact _ _ _ _ _ _ (or_intror (eq_refl _))).
  eapply (cleanup_at _ _ _ _ _ (name_discarded k 15 [])); last by intros.
  change (effect_at (python_change changing_writer AttributeReceiver None 13
    (canonical_key k)) (normalized_write initial_setter k) (Returned tt) (name_discarded k 15 [])).
  eapply (chain_success_at _ _ (canonical_key k) _ (name_returned k 15 [])); last by intros.
  exact (direct_writer (deleter_name AttributeReceiver) 13 [canonical_key k]
    (normalized_write initial_setter k) 15 (eq_refl _) (eq_refl _)).
Qed.
