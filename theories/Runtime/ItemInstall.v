From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace Length
  Indexed IndexDispatch Lookup Mutation Methods MethodArithmetic MethodIteration MethodItems Subscript.

(* Values identify objects, including the receiver 2, original key 3
   and the boxed adjusted index 7. The setter returns its index. *)
Inductive item_event :=
| ConvertKey (key : nat)
| MeasureItems
| BoxIndex (i : Z)
| InvokeItem (f : nat) (args : list nat)
| DropItem (value : nat) (err : option unit).
Record item_world := ItemWorld {
  writable : bool;
  getter_changed : bool;
  item_events : list item_event
}.
Definition empty_items := ItemWorld false false [].
Definition record_item w event :=
  ItemWorld (writable w) (getter_changed w) (item_events w ++ [event]).
Definition install w key := ItemWorld true (getter_changed w) (item_events w ++ [ConvertKey key]).
Definition measure w := ItemWorld (writable w) true (item_events w ++ [MeasureItems]).
Definition conversion_world := install empty_items 3.
Definition measured_world := measure conversion_world.

Definition before_methods := ObjectRecord 1 (ClassBases []) {[getitem_name := 4]} [].
Definition with_writers := put_attribute (put_attribute before_methods setitem_name 6) delitem_name 8.
Definition item_class w :=
  let cls := if writable w then with_writers else before_methods in
  if getter_changed w then put_attribute cls getitem_name 5 else cls.
Definition item_source := ObjectRecord 0 Ordinary ∅ [].
Definition item_plain := ObjectRecord 1 Ordinary ∅ [].
Definition item_meta := ObjectRecord 1 (ClassBases []) ∅ [].
Definition item_graph w : object_heap nat :=
  <[0 := Some (item_class w)]> (<[1 := Some item_meta]> (<[2 := Some item_source]>
    (gset_to_gmap (Some item_plain) ({[3;4;5;6;7;8;9;10]} : gset nat)))).
Definition item_attrs : attribute_model item_world nat unit unit := {|
  graph := item_graph;
  ancestors := λ _ _, [];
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

Definition item_answer (f : nat) (args : list nat) : api_result nat unit :=
  match f, args with
  | 5, [_;key] | 6, [_;key;_] => Returned key
  | 8, [_;_] => Returned 9
  | _, _ => Raised tt
  end.
Definition item_release obj err w after := after = record_item w (DropItem obj err).
Definition item_functions : method_model item_world nat unit unit := {|
  method_attrs := item_attrs;
  direct_plan := λ _ _ _, Some FunctionDescriptor;
  call_function := λ f args w out after,
    out = item_answer f args /\ after = record_item w (InvokeItem f args);
  drop_target := λ t, item_release (method_function t)
|}.
Definition item_policy : item_methods item_world nat unit := {|
  absent_item_method := λ _ _ w _ after, after = w;
  box_subscript := λ i w out after, out = (if Z.eqb i (-1) then Returned 7 else Raised tt)
    /\ after = record_item w (BoxIndex i);
  release_subscript := item_release
|}.
Definition base_writes : write_model item_world nat unit := {|
  is_unicode := λ _ _, False;
  is_dictionary := λ _ _, False;
  write_slots := λ _ _ _, false;
  write_effect := λ _ _ _ _ w out after, out = Raised tt /\ after = w
|}.
Definition base_reads : lookup_model item_world nat unit := {|
  get := λ _ _ _ w out after, out = Raised tt /\ after = w;
  direct_lookup := λ _ _ _, None;
  is_missing := λ _ _, false;
  clear_missing := λ _ w after, after = w;
  discard_value := λ x, item_release x None;
  report := λ _ w after, after = w
|}.

Definition item_called w f args :=
  record_item (record_item w (InvokeItem f (2::args))) (DropItem f (pending (item_answer f (2::args)))).
Definition key_boxed := record_item measured_world (BoxIndex (-1)).
Definition set_return := item_called key_boxed 6 [7;2].
Definition set_finished := record_item (record_item set_return (DropItem 7 None)) (DropItem 7 None).
Definition read_finished := item_called set_finished 5 [3].
Definition delete_finished := record_item (item_called read_finished 8 [3]) (DropItem 9 None).
Definition fetch_finished := record_item (item_called key_boxed 5 [7]) (DropItem 7 None).

Lemma item_trace key f args w :
  find_special item_attrs key w 2 = Some f ->
  effect_at (item_method item_functions item_policy key 2 args) w
    (item_answer f (2::args)) (item_called w f args).
Proof.
  intros Hkey out after.
  change (find_special (method_attrs item_functions) key w 2 = Some f) in Hkey.
  rewrite /item_method /invoke_or Hkey.
  have Htarget : direct_target item_functions f 2 w = Some (Target f (Some 2)) by done.
  rewrite (direct_call _ _ _ _ _ _ _ _ Htarget).
  apply (cleanup_at _ _ _ _ _ (record_item w (InvokeItem f (2::args)))); by intros.
Qed.

Lemma installed_sequence_set :
  effect_at (sequence_update item_functions item_policy (Some 2) 2 (-1))
    measured_world (Returned tt) set_finished.
Proof.
  apply (chain_success_at _ _ 7 _ (record_item set_return (DropItem 7 None))); last by intros.
  apply (chain_success_at _ _ 7 _ key_boxed); first by intros.
  apply (cleanup_at _ _ _ _ _ set_return); last by intros.
  apply (item_trace setitem_name 6 [7;2] key_boxed). done.
Qed.

Lemma installed_sequence_fetch :
  effect_at (sequence_fetch item_functions item_policy 2 (-1))
    measured_world (Returned 7) fetch_finished.
Proof.
  apply (chain_success_at _ _ 7 _ key_boxed); first by intros.
  apply (cleanup_at _ _ _ _ _ (item_called key_boxed 5 [7])); last by intros.
  apply (item_trace getitem_name 5 [7] key_boxed). done.
Qed.

Definition method_present key w x := bool_decide (find_special item_attrs key w x ≠ None).
Definition item_supported action w x :=
  match action with
  | Fetch => method_present getitem_name w x
  | _ => method_present setitem_name w x || method_present delitem_name w x
  end.

Section Install.
  Context {m : Z}.
  Variable count : length_value m.

  Definition installed_table : sequence_model item_world nat unit m := {|
    has_seq_length := λ _ x, Nat.eqb x 2;
    seq_length := λ _ w out after, out = Returned count /\ after = measure w;
    has_action := item_supported;
    missing_action := λ _ _ w _ after, after = w;
    read_item := λ _ _ _ _ _, False;
    write_item := λ _ _ _ _ _ _, False
  |}.
  Definition installed_sequence :=
    method_sequence item_functions item_policy installed_table item_supported.

  Definition installed_model : subscript_model item_world nat unit m := {|
    indexed_items := installed_sequence;
    can_subscript := item_supported Fetch;
    can_update := item_supported Assign;
    has_sequence_table := λ _ x, Nat.eqb x 2;
    is_index := λ _ key, Nat.eqb key 3;
    extract_index := λ key w out after, out = Returned (-3)%Z /\ after = install w key;
    read_mapping := mapping_fetch item_functions item_policy;
    update_mapping := mapping_update item_functions item_policy;
    type_category := λ _ _, PlainObject;
    generic_alias := λ _ _ _ _ _, False;
    class_getitem := λ _ _ _ _, False;
    disabled_getitem := λ x, Nat.eqb x 10;
    apply_class_method := λ _ _ _ _ _, False;
    drop_class_method := item_release;
    subscript_error := λ _ _ _ w _ after, after = w
  |}.
  Definition installed_writes := subscript_writes installed_model base_writes.
  Definition installed_reads := subscript_lookups installed_model base_reads.

  Lemma installation_order :
    can_update installed_model empty_items 2 = false /\
    has_action installed_sequence Assign empty_items 2 = false /\
    update_path installed_model (Some 2) 2 3 empty_items = SequenceUpdate /\
    can_update installed_model conversion_world 2 = true /\
    find_special item_attrs getitem_name conversion_world 2 = Some 4 /\
    find_special item_attrs getitem_name measured_world 2 = Some 5.
  Proof. repeat split; reflexivity. Qed.

  Lemma item_mapping_read :
    effect_at (get installed_reads Item 2 3) set_finished (Returned 3) read_finished.
  Proof.
    intros out after. change (subscript installed_model 2 3 set_finished out after <->
      out = Returned 3 /\ after = read_finished).
    rewrite (mapping_first installed_model 2 3 set_finished (eq_refl _)).
    apply (item_trace getitem_name 5 [3] set_finished). done.
  Qed.

  Lemma item_mapping_delete :
    effect_at (write_call installed_writes ItemWrite 2 3 None)
      read_finished (Returned tt) delete_finished.
  Proof.
    intros out after. rewrite /installed_writes update_item_exact
      (update_mapping_first installed_model base_writes None 2 3 read_finished (eq_refl _)).
    apply (chain_success_at _ _ 9 _ (item_called read_finished 8 [3])); last by intros.
    apply (item_trace delitem_name 8 [3] read_finished). done.
  Qed.

  Hypothesis Hcount : length_Z count = 2%Z.

  Lemma adjusted_item_set :
    effect_at (λ w, sequence_write installed_sequence (Some 2) 2 w (-3)%Z)
      conversion_world (Returned tt) set_finished.
  Proof.
    intros out after. rewrite /sequence_write index_exact /dispatch_index.
    have Hlength : index_path installed_sequence Assign 2 (-3) conversion_world = ViaLength by done.
    rewrite Hlength /index_body.
    apply (chain_success_at _ _ count _ measured_world); first by intros.
    rewrite Hcount. exact installed_sequence_set.
  Qed.

  Lemma item_index_set :
    effect_at (write_call installed_writes ItemWrite 2 3 (Some 2))
      empty_items (Returned tt) set_finished.
  Proof.
    intros out after. rewrite /installed_writes update_item_exact /update_item
      (proj1 (proj2 (proj2 installation_order))) /update_at.
    apply (chain_success_at _ _ (-3)%Z _ conversion_world); first by intros.
    exact adjusted_item_set.
  Qed.

  (* The index remains negative. The new getter returns the very
     same object as the temporary box. *)
  Lemma adjusted_item_fetch :
    effect_at (λ w, sequence_read installed_sequence 2 w (-3)%Z)
      conversion_world (Returned 7) fetch_finished.
  Proof.
    intros out after. rewrite /sequence_read index_exact /dispatch_index.
    have Hlength : index_path installed_sequence Fetch 2 (-3) conversion_world = ViaLength by done.
    rewrite Hlength /index_body.
    apply (chain_success_at _ _ count _ measured_world); first by intros.
    rewrite Hcount. exact installed_sequence_fetch.
  Qed.
End Install.
