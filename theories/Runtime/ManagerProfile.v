From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects Attributes ContextManager Methods.

(* A small descriptor profile. A function found through the receiver's
   class is bound to the receiver. Other class fields denote ready
   callables. The method wrapper is an ordinary logical object with two
   strong edges and has no prescribed concrete representation. *)
Record manager_policy (Id : Type) := ManagerPolicy {
  function_class : Id;
  bound_class : Id;
  missing_error : manager_method -> Id;
  parent_order : Id -> list Id
}.
Arguments ManagerPolicy {Id} _ _ _ _.
Arguments function_class {Id} _.
Arguments bound_class {Id} _.
Arguments missing_error {Id} _.
Arguments parent_order {Id} _.

Inductive manager_plan (Id : Type) :=
| AbsentMethod (e : Id)
| DirectMethod (f : Id)
| BindFunction (f receiver : Id).
Arguments AbsentMethod {Id} _.
Arguments DirectMethod {Id} _.
Arguments BindFunction {Id} _ _.

Section Lookup.
  Context `{Countable Id}.
  Variable policy : manager_policy Id.
  Implicit Types (h : object_heap Id) (f x : Id) (which : manager_method).

  Definition function_slot h f : option unit :=
    match h !! f with
    | Some (Some d) => if bool_decide (class_id d = function_class policy) then Some tt else None
    | _ => None
    end.

  Definition manager_probe h (a : manager_method * Id) :=
    Some (match class_field h (parent_order policy) a.2 (method_name a.1) with
      | None => AbsentMethod (missing_error policy a.1)
      | Some f => match function_slot h f with
        | None => DirectMethod f
        | Some _ => BindFunction f a.2
        end
      end).

  (* Call through a saved wrapper without looking the name up again. *)
  Definition stored_target h x :=
    match h !! x with
    | Some (Some d) =>
        match extra_edges d with
        | [f; receiver] => if bool_decide (class_id d = bound_class policy)
            then Target f (Some receiver) else Target x None
        | _ => Target x None
        end
    | _ => Target x None
    end.

  Lemma stored_target_live h x :
    heap_closed h -> live h x -> target_live h (stored_target h x).
  Proof.
    intros Hclosed Hlive. destruct Hlive as [d Hd].
    have Hx : target_live h (Target x None) by split; [by exists d|done].
    rewrite /stored_target Hd. destruct (extra_edges d) as [|f [|self [|other tail]]] eqn:Hedges;
      try done. destruct (bool_decide _); last done.
    split; apply (proj1 (Hclosed _ _ Hd)); right; right; left;
      rewrite Hedges !elem_of_cons; auto.
  Qed.

  Definition manager_error_class h x :=
    match h !! x with Some (Some d) => class_id d | _ => x end.

  Context `{!Infinite Id}.
  Definition wrapper_id h := fresh (dom h).
  Definition add_wrapper h f x :=
    <[wrapper_id h := Some (method_record (bound_class policy) f x)]> h.

  Lemma wrapper_fresh h : h !! wrapper_id h = None.
  Proof. rewrite -not_elem_of_dom /wrapper_id. apply is_fresh. Qed.

  Lemma wrapper_target h f x :
    stored_target (add_wrapper h f x) (wrapper_id h) = Target f (Some x).
  Proof. by rewrite /stored_target /add_wrapper lookup_insert_eq /= bool_decide_eq_true_2. Qed.

  Definition manager_attrs : attribute_model (object_heap Id) Id unit Id :=
    {| graph := id;
       ancestors := λ _, parent_order policy;
       descriptor := λ h f, DescriptorSlots (function_slot h f) None;
       plain_name := λ _ _ _, None;
       invoke_get := λ _ f x h out after,
         out = Returned (wrapper_id h) ∧ after = add_wrapper h f x;
       invoke_set := λ _ _ _ _ _ _ _, False;
       no_field := λ _ _ _ _ _, False;
       change_field := λ _ _ _ _ _ _, False;
       drop_replaced := λ _ _ _, False;
       general_read := λ _ _ _ _ _, False;
       general_write := λ _ _ _ _ _ _, False |}.

  Local Notation heap := (object_heap Id).
  Local Notation result := (api_result Id Id).

  Variable enter : Id -> heap -> result -> heap -> Prop.
  Variable exit : Id -> exit_arguments Id Id -> heap -> result -> heap -> Prop.
  Variable test : Id -> Id -> heap -> api_result bool Id -> heap -> Prop.

  Definition graph_manager : context_model heap Id unit Id :=
    {| methods := manager_attrs;
       missing_method := λ which _ h e after, e = missing_error policy which ∧ after = h;
       drop_temporary := λ _ _ h after, after = h;
       invoke_enter := enter;
       exception_class := manager_error_class;
       exception_value := id;
       exception_trace := λ _ _, None;
       invoke_exit := exit;
       test_exit_result := test;
       finish_handling := λ _ _ _ h after, after = h |}.

  Definition bind_plan plan h (out : result) after :=
    match plan with
    | AbsentMethod e => out = Raised e ∧ after = h
    | DirectMethod f => out = Returned f ∧ after = h
    | BindFunction f x => out = Returned (wrapper_id h) ∧ after = add_wrapper h f x
    end.

  Lemma manager_probe_exact h which x plan out after :
    manager_probe h (which,x) = Some plan ->
    (bind_method graph_manager which x h out after <-> bind_plan plan h out after).
  Proof.
    rewrite /manager_probe /bind_method /=.
    destruct (class_field _ _ _ _) as [f|].
    - destruct (function_slot h f) as [[]|]; by intros [= <-].
    - intros [= <-]. simpl. split.
      + intros (e & -> & -> & ->). done.
      + intros [-> ->]. by exists (missing_error policy which).
  Qed.
End Lookup.
