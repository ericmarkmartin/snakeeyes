From Stdlib Require Import ZArith PeanoNat ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Methods CallFrame CheckGraph
  Result Effects EffectTrace Interop.
From SnakeEyes.Palladium Require Import SavedGlobalModel GetterHeap PresenceGraph
  PresenceFailure PresenceReroute.

(* A refinement of the callable-name example. The instance binds
   __call__ to 8, which is ignored by the call operator. Its class
   binds __call__ to descriptor 36. A direct method descriptor gets
   self exactly once. A getter may return another callable or raise. *)
Module CallName.
  Import Watched FailedRead.
  Local Open Scope nat_scope.

  Inductive route := Direct | Bound | GetterFailed.

  Definition shadow d := put_attribute d call_name 8.
  Definition owner := put_attribute descriptor_type call_name 36.
  Definition callable := ObjectRecord 37 Ordinary ∅ [2;11;7;15].
  Definition getter_class := put_attribute global_meta get_key 38.
  Definition expanded w : object_heap nat :=
    <[39 := Some (global_plain [2;11;7;15])]> (<[38 := Some (global_plain [36])]>
    (<[37 := Some getter_class]> (<[36 := Some callable]>
    (<[18 := Some owner]> (alter (λ d, shadow <$> d) 14 (heap w)))))).

  Definition strip (d : object_record nat) :=
    ObjectRecord (class_id d) (Objects.kind d) (delete call_name (Objects.attributes d)) (Objects.extra_edges d).
  Definition project (h : object_heap nat) :=
    delete 39 (delete 38 (delete 37 (delete 36
      (alter (λ d, strip <$> d) 14 (alter (λ d, strip <$> d) 18 h))))).

  Lemma closed w : heap_closed (expanded w).
  Proof. apply check_closed_exact. destruct w as [[] log]; vm_compute; reflexivity. Qed.

  Lemma erased w : project (expanded w) = heap w.
  Proof. destruct w as [[] log]; reflexivity. Qed.

  Example lookup_site :
    field_at (expanded initial) 14 call_name = Some 8 ∧
    class_field (expanded initial) (λ _, []) 14 call_name = Some 36 ∧
    class_field (expanded initial) (λ _, []) 36 get_key = Some 38.
  Proof. done. Qed.

  Definition mutate why : effect world nat nat := λ w r t,
    stage w = Attached ∧ r = Raised (error why) ∧ t = advance Detached w.

  Definition getter how why (g d x : nat) : effect world nat nat := λ w r t,
    g = 38 ∧ d = 36 ∧ x = 14 ∧
      match how with
      | Direct => False
      | Bound => succeed 39 w r t
      | GetterFailed => mutate why w r t
      end.

  Definition routes how why : attribute_model world nat nat nat := {|
    graph := expanded;
    ancestors := λ _ _, [];
    descriptor := λ w d, DescriptorSlots
      (class_field (expanded w) (λ _, []) d get_key)
      (class_field (expanded w) (λ _, []) d set_key);
    plain_name := λ _ _ _, None;
    invoke_get := getter how why;
    invoke_set := λ _ _ _ _ _ _ _, False;
    no_field := λ _ _ _ _ _, False;
    change_field := λ _ _ _ _ _ _, False;
    drop_replaced := λ _ _ _, False;
    general_read := λ _ _ _ _ _, False;
    general_write := λ _ _ _ _ _ _, False
  |}.

  Definition invoke how why : positional world nat nat := λ f xs w r t,
    match how with
    | Direct => f = 36 ∧ xs = [14] ∧ mutate why w r t
    | Bound => f = 39 ∧ xs = [] ∧ mutate why w r t
    | GetterFailed => False
    end.

  Definition methods how why : method_model world nat nat nat := {|
    method_attrs := routes how why;
    direct_plan := λ _ d x,
      match how with
      | Direct => if andb (Nat.eqb d 36) (Nat.eqb x 14) then Some FunctionDescriptor else None
      | _ => None
      end;
    call_function := invoke how why;
    drop_target := λ _ _ w t, t = w
  |}.

  Definition missing (_ : nat) : effect world nat nat := λ w r t, r = Raised 15 ∧ t = w.
  Definition action how why := framed_method (methods how why)
    (positional_frame (methods how why)) call_name missing 14 [].

  Definition prepared how why : api_result (method_target nat) nat :=
    match how with
    | Direct => Returned (Target 36 (Some 14))
    | Bound => Returned (Target 39 None)
    | GetterFailed => Raised (error why)
    end.

  Definition before_call how :=
    match how with GetterFailed => changed | _ => initial end.

  Lemma prepare_call how why :
    effect_at (prepare_target (methods how why) 36 14)
      initial (prepared how why) (before_call how).
  Proof.
    destruct how.
    - by intros r t.
    - change (effect_at (chain (getter Bound why 38 36 14)
        (λ y, succeed (Target y None))) initial (Returned (Target 39 None)) initial).
      eapply (chain_success_at _ _ 39 _ initial).
      + intros r t. rewrite /getter /succeed. naive_solver.
      + by intros r t.
    - change (effect_at (chain (getter GetterFailed why 38 36 14)
        (λ y, succeed (Target y None))) initial (Raised (error why)) changed).
      apply chain_error_at. intros r t. rewrite /getter /mutate. naive_solver.
  Qed.

  Lemma from_initial how why :
    effect_at (action how why) initial (Raised (error why)) changed.
  Proof.
    change (effect_at (chain (prepare_target (methods how why) 36 14)
      (call_prepared (methods how why) (positional_frame (methods how why)) []))
      initial (Raised (error why)) changed).
    pose proof (prepare_call how why) as H.
    destruct how.
    - eapply chain_success_at; first exact H.
      eapply (cleanup_at _ _ _ _ _ changed); last done.
      change (effect_at (invoke Direct why 36 [14]) initial (Raised (error why)) changed).
      intros r t. rewrite /invoke /mutate. naive_solver.
    - eapply chain_success_at; first exact H.
      eapply (cleanup_at _ _ _ _ _ changed); last done.
      change (effect_at (invoke Bound why 39 []) initial (Raised (error why)) changed).
      intros r t. rewrite /invoke /mutate. naive_solver.
    - apply chain_error_at. exact H.
  Qed.

  Theorem refines_callback how why r t :
    action how why initial r t <-> NameSlot.callback why 14 [] initial r t.
  Proof. rewrite (from_initial how why). rewrite /NameSlot.callback. naive_solver. Qed.
End CallName.
