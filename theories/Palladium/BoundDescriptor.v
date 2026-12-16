From Stdlib Require Import Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Attributes Methods Text
  CodeNames.
From SnakeEyes.Palladium Require Import SavedGlobalModel BoundGraph.

Inductive method_getter := BindTarget | ReplaceTarget.
Definition method_slots (d : nat) :=
  match d with
  | 5 | 8 => DescriptorSlots (Some BindTarget) None
  | 14 => DescriptorSlots (Some ReplaceTarget) (Some ReplaceTarget)
  | _ => DescriptorSlots None None
  end.

(* Only the registered pair of getters on the example receiver is
   modeled. A normal function descriptor allocates a wrapper. A data
   descriptor replaces the class entry before returning or raising. *)
Definition run_getter op d x : effect method_world nat nat := λ w r u,
  x = 2 ∧ match op with
  | BindTarget => d = selected_target w.1 ∧
      r = Returned (fresh_wrapper w.2) ∧ u = allocate_wrapper w
  | ReplaceTarget => d = 14 ∧ r = switch_answer w.1 ∧ u = change_method w
  end.

Definition method_attributes : attribute_model method_world nat method_getter nat := {|
  graph := method_heap;
  ancestors := λ _ _, [];
  descriptor := λ _, method_slots;
  plain_name := λ w _ name, payload binding_strings w.1 name;
  invoke_get := run_getter;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ w e after, e = 7 ∧ after = w;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Lemma method_route w key d :
  attributes (method_class w.1) !! key = Some d ->
  read_route_at method_attributes w 2 key = select_read method_slots (Some d) None.
Proof.
  intros Hfield.
  have Hclass : class_field (method_heap w) (λ _, []) 2 key = Some d.
  { eapply class_field_here with (d := global_receiver) (c := method_class w.1); last done.
    - rewrite /object_at prior_entries; [done|lia].
    - rewrite /object_at prior_entries; [done|cbn [global_receiver class_id]; lia]. }
  change (select_read method_slots (class_field (method_heap w) (λ _, []) 2 key)
    (field_at (method_heap w) 2 key) = select_read method_slots (Some d) None).
  rewrite Hclass /field_at prior_entries; [done|lia].
Qed.

Lemma target_descriptor w :
  read_route_at method_attributes w 2 target_key = CallGetter (selected_target w.1) BindTarget.
Proof.
  rewrite (method_route w _ (selected_target w.1)).
  - by destruct w as [[] history].
  - unfold method_class, put_attribute. cbn [attributes]. by rewrite lookup_insert_eq.
Qed.

Lemma trigger_descriptor w :
  read_route_at method_attributes w 2 trigger_key = CallGetter 14 ReplaceTarget.
Proof.
  rewrite (method_route w _ 14); first done.
  unfold method_class, put_attribute. cbn [attributes].
  rewrite lookup_insert_ne; first done. by discriminate.
Qed.

Lemma bind_target_at w :
  effect_at (generic_get method_attributes 2 12) w
    (Returned (fresh_wrapper w.2)) (allocate_wrapper w).
Proof.
  have Hname : plain_name method_attributes w 2 12 = Some target_key :=
    proj2 (name_payload _ _ _ 0 12 target_key (proj1 (binding_names_valid w.1)) eq_refl).
  intros r u. rewrite /generic_get Hname target_descriptor.
  change (2 = 2 ∧ selected_target w.1 = selected_target w.1 ∧
    r = Returned (fresh_wrapper w.2) ∧ u = allocate_wrapper w <->
    r = Returned (fresh_wrapper w.2) ∧ u = allocate_wrapper w). naive_solver.
Qed.

Lemma replace_target_at w :
  effect_at (generic_get method_attributes 2 13) w (switch_answer w.1) (change_method w).
Proof.
  have Hname : plain_name method_attributes w 2 13 = Some trigger_key :=
    proj2 (name_payload _ _ _ 0 13 trigger_key (proj2 (binding_names_valid w.1)) eq_refl).
  intros r u. rewrite /generic_get Hname trigger_descriptor.
  change (2 = 2 ∧ 14 = 14 ∧ r = switch_answer w.1 ∧ u = change_method w <->
    r = switch_answer w.1 ∧ u = change_method w). naive_solver.
Qed.

(* The function getter must also rule out an instance override. *)
Example instance_hides_target phase obj :
  select_read method_slots (Some (selected_target phase)) (Some obj) = ReadValue obj.
Proof. apply instance_shadows. right. by destruct phase. Qed.
