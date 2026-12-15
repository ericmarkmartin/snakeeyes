From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Attributes Methods
  Calls Lookup TypeCall CallFrame MethodConstructor CallDispatch.

(* Calling class 1 invokes its __new__ (3). The creator replaces
   subclass 2's initializer (4) with 5, then returns a new instance 11.
   The same arguments can be forwarded to the new initializer and to
   the inherited __call__ (6). In a second mode the creator returns
   unrelated object 10. No operation dispatches via __instancecheck__. *)
Inductive constructor_mode := ReadyResult | BadResult | ForeignResult | InitFault | NewFault.
Inductive constructor_error := InvalidReturn | CallbackFault.
Inductive constructor_event :=
| ReadNew (cls : nat)
| InvokeFrame (target : method_target nat) (args : packed_args nat)
| DropTarget (target : method_target nat) (err : option constructor_error)
| BadReturn (v : nat)
| DropValue (v : nat) (err : option constructor_error).

Record constructor_world := ConstructorWorld {
  constructor_heap : object_heap nat;
  scenario : constructor_mode;
  call_events : list constructor_event
}.

Definition ctor_meta := ObjectRecord 0 (ClassBases []) ∅ [].
Definition ctor_base := put_attribute (put_attribute ctor_meta new_name 3) call_name 6.
Definition ctor_child := put_attribute (ObjectRecord 0 (ClassBases [1]) ∅ []) init_name 4.
Definition ctor_leaf := ObjectRecord 12 Objects.Ordinary ∅ [].
Definition ctor_tuple := ObjectRecord 12 (TupleItems [10]) ∅ [].
Definition ctor_dict := ObjectRecord 12 Objects.Ordinary ∅ [10].
Definition ctor_invalid := ObjectRecord 12 Objects.Ordinary ∅ [11].
Definition ctor_instance := ObjectRecord 2 Objects.Ordinary ∅ [].
Definition ctor_initial : object_heap nat :=
  <[0 := Some ctor_meta]> (<[1 := Some ctor_base]> (<[2 := Some ctor_child]>
  (<[8 := Some ctor_dict]> (<[9 := Some ctor_tuple]> (<[12 := Some ctor_meta]>
    (gset_to_gmap (Some ctor_leaf) ({[3;4;5;6;7;10;14;15]} : gset nat))))))).
Definition ctor_changed := <[2 := Some (put_attribute ctor_child init_name 5)]> ctor_initial.
Definition ctor_ready := <[11 := Some ctor_instance]> ctor_changed.
Definition ctor_bad := <[13 := Some ctor_invalid]> ctor_ready.
Definition ctor_args : packed_args nat := (Some 9,Some 8).
Definition ctor_empty : packed_args nat := (None,None).
Definition begin_call m := ConstructorWorld ctor_initial m [].
Definition ctor_event w event :=
  ConstructorWorld (constructor_heap w) (scenario w) (call_events w ++ [event]).
Definition update_call w h event := ConstructorWorld h (scenario w) (call_events w ++ [event]).

Definition ctor_bases (cls : nat) := match cls with 2 => [1] | _ => [] end.
Definition ctor_type w obj :=
  match constructor_heap w !! obj with Some (Some d) => class_id d | _ => 0 end.
Definition ctor_types : call_model constructor_world nat constructor_error := {|
  tuple_args := λ w x, object_at (constructor_heap w) x ctor_tuple;
  dict_args := λ w x, object_at (constructor_heap w) x ctor_dict;
  dispatch := λ _ x, match x with 0 => VectorCall | 1 | 11 => CallSlot | _ => NotCallable end;
  invoke := λ _ _ _ _ _ _ _, False;
  actual_type := ctor_type;
  is_type := λ w, is_class (constructor_heap w);
  flags := λ _ _, 0%Z;
  subtype := λ _ actual cls, bool_decide (actual = cls ∨ cls ∈ ctor_bases actual);
  test_type := λ _ _ _ _ _ _, False;
  type_field_value := λ _ _ _ _ _, False;
  is_text := λ _ x, x = 14
|}.

Definition ctor_attrs : attribute_model constructor_world nat unit constructor_error := {|
  graph := constructor_heap;
  ancestors := λ _, ctor_bases;
  descriptor := λ _ _, DescriptorSlots None None;
  plain_name := λ _ _ k, if Nat.eqb k 14 then Some new_name else None;
  invoke_get := λ _ _ _ _ _ _, False;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition ctor_methods : method_model constructor_world nat unit constructor_error := {|
  method_attrs := ctor_attrs;
  direct_plan := λ _ _ _, Some FunctionDescriptor;
  call_function := λ _ _ _ _ _, False;
  drop_target := λ t err w after, after = ctor_event w (DropTarget t err)
|}.

Definition ctor_lookup : lookup_model constructor_world nat constructor_error := {|
  get := λ kind cls k w out after,
    match kind, k, field_at (constructor_heap w) cls new_name with
    | Attribute, 14, Some f => out = Returned f ∧ after = ctor_event w (ReadNew cls)
    | _, _, _ => False
    end;
  direct_lookup := λ _ _ _, None;
  is_missing := λ _ _, false;
  clear_missing := λ _ _ _, False;
  discard_value := λ _ _ _, False;
  report := λ _ _ _, False
|}.

Definition new_answer m : api_result nat constructor_error :=
  match m with ForeignResult => Returned 10 | NewFault => Raised CallbackFault | _ => Returned 11 end.
Definition init_answer m : api_result nat constructor_error :=
  match m with BadResult => Returned 13 | InitFault => Raised CallbackFault | _ => Returned 7 end.
Definition ctor_answer (t : method_target nat) m :=
  match method_function t, leading_argument t with
  | 3, Some 1 => new_answer m
  | 5, Some 11 => init_answer m
  | 6, Some 11 => Returned 11
  | _, _ => Raised CallbackFault
  end.

Definition ctor_invoke t a w :=
  let h := constructor_heap w in
  let next := match ctor_answer t (scenario w), method_function t with
    | Returned 11, 3 => <[11 := Some ctor_instance]>
        (<[2 := Some (put_attribute ctor_child init_name 5)]> h)
    | Returned 13, 5 => <[13 := Some ctor_invalid]> h
    | _, _ => h
    end in update_call w next (InvokeFrame t a).

Definition ctor_release v err w :=
  let h := constructor_heap w in
  let next := match v with 11 | 13 => <[v := None]> h | _ => h end in
  update_call w next (DropValue v err).
Definition ctor_drop v err w after := after = ctor_release v err w.

(* This finite example has one allocation site per temporary. Restrict
   those transitions to the expected source heap, so repetition cannot
   allocate over a previous instance or a retired identity. *)
Definition ctor_entry t w :=
  match method_function t with
  | 3 => constructor_heap w = ctor_initial
  | 5 | 6 => constructor_heap w = ctor_ready
  | _ => False
  end.

Definition ctor_slots : constructor_methods constructor_world nat (packed_args nat) unit constructor_error := {|
  class_methods := ctor_methods;
  invoke_frame := λ t a w out after, ctor_entry t w ∧
    out = ctor_answer t (scenario w) ∧ after = ctor_invoke t a w;
  lookup_new := lookup_new_from ctor_lookup (λ _, 14);
  missing_call := λ _ _ _ _, False;
  missing_init := λ _ _ _ _, False;
  none_object := 7;
  invalid_init := λ v w err after, err = InvalidReturn ∧ after = ctor_event w (BadReturn v);
  release_value := ctor_drop
|}.

Definition ctor_protocol : constructor_model constructor_world nat (packed_args nat) unit unit constructor_error := {|
  constructor_types := ctor_types;
  builtin_type := 0;
  argument_form := packed_form (λ _ x, if Nat.eqb x 9 then [10] else []) (λ _ _, false);
  creator_slot := λ _ x, if Nat.eqb x 1 then Some tt else None;
  invoke_creator := λ _ _ _ _ _ _, False;
  initializer_slot := λ _ x, if Nat.eqb x 2 then Some tt else None;
  invoke_initializer := λ _ _ _ _ _ _, False;
  creation_fault := λ _ _ _ _ _ _, False;
  release_created := ctor_drop
|}.
Definition ctor_installed := install_methods ctor_slots ctor_protocol (λ _, true) (λ _, true).
Definition ctor_plan := method_applications
  (λ _ _ f, match f with 0 | 1 => TypeApplication | 11 => MethodApplication | _ => ExistingCall end)
  ctor_installed ctor_slots.
Definition ctor_calls := installed_calls ctor_types ctor_plan.
Definition ctor_apply := packed_call ctor_calls.

Definition ctor_creator := Target 3 (Some 1).
Definition ctor_initializer := Target 5 (Some 11).
Definition ctor_callable := Target 6 (Some 11).
Definition new_selected m := ctor_event (begin_call m) (ReadNew 1).
Definition new_invoked m a := ctor_invoke ctor_creator a (new_selected m).
Definition created m a := ctor_release 3 (pending (new_answer m)) (new_invoked m a).
Definition init_invoked m a := ctor_invoke ctor_initializer a (created m a).
Definition init_return m a := ctor_event (init_invoked m a) (DropTarget ctor_initializer (pending (init_answer m))).
Definition ctor_success a := ctor_release 7 None (init_return ReadyResult a).
Definition ctor_failed a := ctor_event (init_return BadResult a) (BadReturn 13).
Definition ctor_rejected a := ctor_release 13 (Some InvalidReturn) (ctor_failed a).
Definition ctor_abandoned a := ctor_release 11 (Some InvalidReturn) (ctor_rejected a).
Definition ctor_aborted a := ctor_release 11 (Some CallbackFault) (init_return InitFault a).
Definition ctor_self a b := ctor_event (ctor_invoke ctor_callable b (ctor_success a))
  (DropTarget ctor_callable None).

Lemma ctor_frame t a w :
  ctor_entry t w ->
  effect_at (invoke_frame ctor_slots t a) w (ctor_answer t (scenario w)) (ctor_invoke t a w).
Proof. intros H out after. split; [by intros [_ ?]|by split]. Qed.

Lemma ctor_create m a :
  effect_at (invoke_creator ctor_installed tt 1 a) (begin_call m) (new_answer m) (created m a).
Proof.
  apply (creator_invoked ctor_slots 1 a 3 _ (new_selected m) _ (new_invoked m a)).
  - by intros.
  - exact (ctor_frame ctor_creator a (new_selected m) (eq_refl _)).
  - by intros.
Qed.

Lemma ctor_target key absent f x a w :
  find_special ctor_attrs key w x = Some f ->
  direct_target ctor_methods f x w = Some (Target f (Some x)) ->
  ctor_entry (Target f (Some x)) w ->
  let t := Target f (Some x) in
  let out := ctor_answer t (scenario w) in
  effect_at (framed_method ctor_methods (invoke_frame ctor_slots) key absent x a) w out
    (ctor_event (ctor_invoke t a w) (DropTarget t (pending out))).
Proof.
  intros Hfield Htarget Hentry t answer out after.
  rewrite (framed_direct ctor_methods (invoke_frame ctor_slots) key absent f x a w t out after Hfield Htarget).
  exact (cleanup_at _ (drop_target ctor_methods) t w answer (ctor_invoke t a w)
    (ctor_event (ctor_invoke t a w) (DropTarget t (pending answer)))
    (ctor_frame t a w Hentry) (λ _, iff_refl _) out after).
Qed.

Lemma ctor_select m a :
  new_answer m = Returned 11 ->
  choose_initializer ctor_installed 1 11 (created m a) = Some tt.
Proof. destruct m; done. Qed.

Lemma ctor_init_method m a :
  new_answer m = Returned 11 ->
  effect_at (init_result ctor_slots 11 a) (created m a) (init_answer m) (init_return m a).
Proof.
  intros H. have Hready : constructor_heap (created m a) = ctor_ready by destruct m.
  apply (ctor_target init_name (missing_init ctor_slots) 5 11 a (created m a)).
  - by destruct m.
  - by destruct m.
  - exact Hready.
Qed.

Lemma ctor_type_application m a answer final :
  effect_at (type_call ctor_installed 1 a) (begin_call m) answer final ->
  effect_at (ctor_apply 1 a) (begin_call m) answer final.
Proof.
  intros H out after. rewrite /ctor_apply /ctor_calls installed_exact.
  exact (H out after).
Qed.

Lemma ctor_subclass a :
  effect_at (ctor_apply 1 a) (begin_call ReadyResult) (Returned 11) (ctor_success a).
Proof.
  apply ctor_type_application.
  apply (initialized _ _ _ _ tt _ (created ReadyResult a) tt); first done.
  - exact (ctor_create ReadyResult a).
  - exact (ctor_select ReadyResult a (eq_refl _)).
  - apply (initializer_returned_none ctor_slots 11 a _ (init_return ReadyResult a)); last by intros.
    exact (ctor_init_method ReadyResult a (eq_refl _)).
Qed.

Lemma ctor_foreign a :
  effect_at (ctor_apply 1 a) (begin_call ForeignResult) (Returned 10) (created ForeignResult a).
Proof.
  apply ctor_type_application. apply (no_initializer _ _ _ _ tt); [done| |done].
  exact (ctor_create ForeignResult a).
Qed.

Lemma ctor_reject a :
  effect_at (ctor_apply 1 a) (begin_call BadResult) (Raised InvalidReturn) (ctor_abandoned a).
Proof.
  apply ctor_type_application.
  apply (initialization_error _ _ _ _ tt 11 (created BadResult a) tt _ (ctor_rejected a));
    [done|exact (ctor_create BadResult a)|done| |by intros].
  apply (initializer_returned_value ctor_slots 11 a _ 13 (init_return BadResult a) _ (ctor_failed a));
    [done|exact (ctor_init_method BadResult a (eq_refl _))|by intros|by intros].
Qed.

Lemma ctor_init_error a :
  effect_at (ctor_apply 1 a) (begin_call InitFault) (Raised CallbackFault) (ctor_aborted a).
Proof.
  apply ctor_type_application.
  apply (initialization_error _ _ _ _ tt 11 (created InitFault a) tt _ (init_return InitFault a));
    [done|exact (ctor_create InitFault a)|done| |by intros].
  apply (initializer_raised ctor_slots). exact (ctor_init_method InitFault a (eq_refl _)).
Qed.

Lemma ctor_new_error a :
  effect_at (ctor_apply 1 a) (begin_call NewFault) (Raised CallbackFault) (created NewFault a).
Proof.
  apply ctor_type_application. apply (creator_error _ _ _ _ tt); first done.
  exact (ctor_create NewFault a).
Qed.

Lemma ctor_inherited_call a b :
  effect_at (ctor_apply 11 b) (ctor_success a) (Returned 11) (ctor_self a b).
Proof.
  intros out after. rewrite /ctor_apply /ctor_calls installed_exact.
  exact (ctor_target call_name (missing_call ctor_slots) 6 11 b (ctor_success a)
    (eq_refl _) (eq_refl _) (eq_refl _) out after).
Qed.

Lemma ctor_query m :
  effect_at (ctor_apply 0 (Some 9,None)) (begin_call m) (Returned 12) (begin_call m).
Proof.
  intros out after. rewrite /ctor_apply /ctor_calls installed_exact.
  exact (type_query ctor_installed (Some 9,None) (begin_call m) 10 (eq_refl _) out after).
Qed.

Lemma ctor_order a :
  call_events (ctor_abandoned a) =
    [ReadNew 1; InvokeFrame ctor_creator a; DropValue 3 None;
     InvokeFrame ctor_initializer a; DropTarget ctor_initializer None; BadReturn 13;
     DropValue 13 (Some InvalidReturn); DropValue 11 (Some InvalidReturn)].
Proof. done. Qed.

Definition ctor_outcome m :=
  match m with
  | ReadyResult => Returned 11
  | BadResult => Raised InvalidReturn
  | ForeignResult => Returned 10
  | InitFault | NewFault => Raised CallbackFault
  end.

Definition ctor_after m a :=
  match m with
  | ReadyResult => ctor_success a
  | BadResult => ctor_abandoned a
  | InitFault => ctor_aborted a
  | ForeignResult | NewFault => created m a
  end.

Lemma ctor_complete m a :
  effect_at (ctor_apply 1 a) (begin_call m) (ctor_outcome m) (ctor_after m a).
Proof.
  destruct m; [apply ctor_subclass|apply ctor_reject|apply ctor_foreign|
    apply ctor_init_error|apply ctor_new_error].
Qed.
