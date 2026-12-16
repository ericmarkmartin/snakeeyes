From Stdlib Require Import String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace
  Attributes ContextManager Text CodeNames.
From SnakeEyes.Palladium Require Import SavedGlobalModel GetterHeap.

Local Open Scope nat_scope.

(* Entry and exit are callable objects already capturing what they
   need. The class's field descriptor rewrites __exit__ during entry.
   5 is the original exit, 14 its non-callable replacement. *)
Definition bound_exit w := match w with Installed _ => 5 | Replaced => 14 end.
Definition entry_reply w : api_result nat nat :=
  match w with Installed true => Raised 11 | _ => Returned 2 end.
Definition manager_class w :=
  put_attribute (put_attribute (put_attribute global_meta read_key 9)
    (method_name EnterMethod) 3) (method_name ExitMethod) (bound_exit w).
(* The two outer with-statements use distinct code identities.
   Both hold the same immutable name tuple as the entry frame.
   The nested example at 22, handler at 23 and three cleanup
   examples at 24–26 use only their parameters. The re-raise
   examples at 27–29 also need no constants or names. *)
Definition manager_base : object_heap nat :=
  <[20 := Some (global_plain [10])]> (<[21 := Some (global_plain [10])]>
  (<[0 := Some global_meta]> (<[2 := Some global_receiver]>
  (<[3 := Some (global_plain [4])]> (<[4 := Some (global_plain [2;10])]>
  (<[5 := Some (global_plain [15])]> (<[15 := Some (global_plain [8])]>
  (<[10 := Some (global_names [6])]>
    (gset_to_gmap (Some (global_plain [])) ({[6;7;8;9;11;12;13;14;16;17;18;19;22;23;24;25;26;27;28;29]} : gset nat)))))))))).
Definition manager_heap w := <[1 := Some (manager_class w)]> manager_base.

Lemma manager_closed w : heap_closed (manager_heap w).
Proof. apply check_closed_exact. by destruct w; vm_compute. Qed.
Lemma manager_table w : code_table (manager_heap w) 4 1 10 (name_ids read_names).
Proof. by exists (global_plain [2;10]),(global_names [6]). Qed.
Local Lemma amend_class (h : object_heap nat) d key a b :
  <[1 := Some (put_attribute (put_attribute d key a) key b)]>
    (<[1 := Some (put_attribute d key a)]> h) = <[1 := Some (put_attribute d key b)]> h.
Proof. by rewrite insert_insert_eq /put_attribute /= insert_insert_eq. Qed.
Lemma manager_edit w :
  <[1 := Some (put_attribute (manager_class w) (method_name ExitMethod) 14)]>
    (manager_heap w) = manager_heap Replaced.
Proof. apply amend_class. Qed.

Lemma manager_classes w x d : object_at (manager_heap w) x d ->
  class_id d = 0 ∨ class_id d = 1.
Proof.
  rewrite /object_at /manager_heap /manager_base. intros Hx.
  repeat (rewrite lookup_insert_Some in Hx; destruct Hx as [[_ [= <-]]|[_ Hx]]); try solve [left; reflexivity|right; reflexivity].
  apply lookup_gset_to_gmap_Some in Hx as [_ [= <-]]. by left.
Qed.

Definition manager_attrs_with (reply : access_state -> api_result nat nat) : attribute_model access_state nat unit nat := {|
  graph := manager_heap;
  ancestors := λ _ _, [];
  descriptor := λ _ d, if Nat.eqb d 9 then DescriptorSlots (Some tt) (Some tt)
                        else DescriptorSlots None None;
  plain_name := λ w _ name, payload access_strings w name;
  invoke_get := λ _ _ _ w out after, out = reply w ∧ after = Replaced;
  invoke_set := λ _ _ _ _ w out after, out = Raised 11 ∧ after = w;
  no_field := λ _ _ w e after, e = 11 ∧ after = w;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition manager_attrs := manager_attrs_with entry_reply.

Lemma entry_effect_with reply w :
  effect_at (generic_get (manager_attrs_with reply) 2 6) w (reply w) Replaced.
Proof.
  destruct (name_payload _ _ _ 0 6 read_key (proj1 (access_names w)) eq_refl)
    as [_ Hname].
  have Hplain : plain_name (manager_attrs_with reply) w 2 6 = Some read_key := Hname.
  have Hroute : read_route_at (manager_attrs_with reply) w 2 read_key = CallGetter 9 tt.
  { change (select_read (descriptor (manager_attrs_with reply) w)
      (class_field (manager_heap w) (λ _, []) 2 read_key)
      (field_at (manager_heap w) 2 read_key) = CallGetter 9 tt).
    have Hfield : class_field (manager_heap w) (λ _, []) 2 read_key = Some 9 by done.
    rewrite Hfield. by eapply data_getter_first with (f := tt). }
  intros out after. by rewrite /generic_get Hplain Hroute.
Qed.

Lemma entry_effect w :
  effect_at (generic_get manager_attrs 2 6) w (entry_reply w) Replaced.
Proof. apply entry_effect_with. Qed.

Lemma direct_special which x w d :
  class_field (manager_heap w) (λ _,[]) x (method_name which) = Some d ->
  getter (descriptor manager_attrs w d) = None.
Proof.
  rewrite /class_field.
  destruct (manager_heap w !! x) as [[r|]|] eqn:Hx; try discriminate.
  destruct (manager_classes _ _ _ Hx) as [-> | ->].
  - by destruct which; discriminate.
  - destruct which; cbn [first_field].
    + change (Some 3 = Some d -> getter (descriptor manager_attrs w d) = None). by intros [= <-].
    + change (Some (bound_exit w) = Some d -> getter (descriptor manager_attrs w d) = None). intros [= <-]. by destruct w.
Qed.
