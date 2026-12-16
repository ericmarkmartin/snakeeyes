From Stdlib Require Import String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Objects CheckGraph ExceptionStack
  Metadata Errors.
From SnakeEyes.Palladium Require Import SavedGlobalModel StatementRaise CatchPattern CatchDecision.

Local Open Scope nat_scope.

(* A closed test profile. Exception 13 has class 31. Its replacements
   are 16 (TypeError) and 17 (a failure while evaluating a guard).
   Both replacements start with no context. A failure in the scope
   of 13 stores the original as an edge of the replacement. *)
Definition link_world := (bool * bool)%type.
Definition unlinked : link_world := (false,false).
Definition context_key := Metadata.ascii "__context__".
Definition linked_record cls (linked : bool) :=
  let plain := ObjectRecord cls Ordinary ∅ [] in
  if linked then put_attribute plain context_key 13 else plain.
Definition child_class := ObjectRecord 0 (ClassBases [30]) ∅ [].

Definition catch_base : object_heap nat :=
  <[0 := Some global_meta]>
  (<[30 := Some global_meta]>
  (<[31 := Some child_class]>
  (<[32 := Some child_class]>
  (<[33 := Some child_class]>
  (<[39 := Some child_class]>
  (<[13 := Some (linked_record 31 false)]>
  (<[34 := Some (global_names [32;30])]>
  (<[35 := Some (global_names [])]>
  (<[36 := Some (global_names [31;6])]>
  (<[37 := Some (global_names [34])]>
    (gset_to_gmap (Some (global_plain [])) ({[6;8;12;14;40]} : gset nat)))))))))))).
Definition catch_heap (w : link_world) :=
  <[16 := Some (linked_record 33 w.1)]>
  (<[17 := Some (linked_record 39 w.2)]> catch_base).
Definition context_of w x :=
  match catch_heap w !! x with Some (Some d) => attributes d !! context_key | _ => None end.

Lemma catch_closed w : heap_closed (catch_heap w).
Proof. apply check_closed_exact. by destruct w as [[] []]; vm_compute. Qed.

Definition is_error_class x := bool_decide (x = 30 ∨ x = 31 ∨ x = 32 ∨ x = 33 ∨ x = 39).
Definition is_error x := bool_decide (x = 13 ∨ x = 16 ∨ x = 17).
Definition error_type x :=
  if bool_decide (x = 13) then 31 else if bool_decide (x = 16) then 33 else 39.
Definition tuple_target x :=
  if bool_decide (x = 34) then Some [32;30] else
  if bool_decide (x = 35) then Some [] else
  if bool_decide (x = 36) then Some [31;6] else
  if bool_decide (x = 37) then Some [34] else None.

Definition catch_view (s : handler_stack nat) : exception_view link_world nat nat := {|
  instance := id;
  instance_of := λ (_ : link_world) x, if is_error x then Some x else None;
  class_of := λ _ x, error_type x;
  class_valid := λ _ x, is_error_class x = true;
  subclass := λ _ x y, Nat.eqb x y || Nat.eqb y 30;
  group_items := λ _ x, tuple_target x;
  traceback := λ _ _,None;
  handled := λ _,visible_handler s;
  none_object := 12;
  instance_sound := ltac:(
    intros w x e; unfold is_error; case_bool_decide as H; last discriminate;
    intros [= <-]; destruct H as [->|[->| ->]]; done);
  subclass_refl := ltac:(intros w x _; change (Nat.eqb x x || Nat.eqb x 30 = true); by rewrite Nat.eqb_refl)
|}.

(* The class test, tuple contents and exception classes supplied
   to Runtime.Errors agree with the corresponding graph records. *)
Lemma catch_class_record w x :
  is_error_class x = true ->
  object_at (catch_heap w) x (if Nat.eqb x 30 then global_meta else child_class).
Proof. rewrite /is_error_class bool_decide_eq_true. by intros [->|[->|[->|[->| ->]]]]. Qed.
Lemma catch_tuple_record w x xs :
  tuple_target x = Some xs -> object_at (catch_heap w) x (global_names xs).
Proof.
  unfold tuple_target. repeat case_bool_decide; subst; try discriminate; by intros [= <-].
Qed.
Lemma catch_instance_record w s x e :
  instance_of (catch_view s) w x = Some e ->
  ∃ d, object_at (catch_heap w) x d ∧ class_id d = class_of (catch_view s) w e.
Proof.
  change ((if is_error x then Some x else None) = Some e ->
    ∃ d, object_at (catch_heap w) x d ∧ class_id d = error_type e).
  unfold is_error. case_bool_decide as H; last discriminate.
  intros [= <-]. destruct H as [->|[->| ->]].
  - by exists (linked_record 31 false).
  - exists (linked_record 33 w.1). by destruct w as [[] b].
  - exists (linked_record 39 w.2). by destruct w as [b []].
Qed.

Inductive replacement := InvalidType | FailedGuard.
Definition replacement_id kind := match kind with InvalidType => 16 | FailedGuard => 17 end.
Definition mark_context kind (w : link_world) : link_world :=
  match kind with InvalidType => (true,w.2) | FailedGuard => (w.1,true) end.
Definition report kind (active : nat) : inactive_service link_world nat :=
  λ w e u, e = replacement_id kind ∧ u = if Nat.eqb active 13 then mark_context kind w else w.
Definition catch_model s :=
  CatchPolicy (catch_view s) (λ _,is_error_class) (λ _ _,iff_refl _)
    (λ active _,report InvalidType active).
Definition call_failure s : inactive_service link_world nat :=
  match visible_handler s with Some e => report FailedGuard e | None => reserved_error 13 end.

Lemma report_chains kind w x t :
  report kind 13 w x t ->
  x ≠ 13 ∧ context_of t x = Some 13 ∧ live (catch_heap t) 13.
Proof.
  intros [-> ->]. destruct kind; split; try done; split; try done;
    by exists (linked_record 31 false).
Qed.

Lemma context_starts_empty :
  context_of unlinked 16 = None ∧ context_of unlinked 17 = None.
Proof. done. Qed.

(* Tuple 36 has a matching class followed by an ordinary object.
   Tuple 37 nests tuple 34. Neither is a Python catch target. *)
Example invalid_after_match s w :
  accepts (catch_view s) w 31 [31] = true ∧
    check_pattern (catch_view s) w is_error_class 36 = None.
Proof. done. Qed.
Example nested_c_target s w :
  targets (catch_view s) w 37 [32;30] ∧
    check_pattern (catch_view s) w is_error_class 37 = None.
Proof.
  split; last done.
  apply (TargetGroup _ _ _ [34] [[32;30]]); first done.
  constructor; last constructor. apply pattern_targets, Flat; first done.
  repeat constructor.
Qed.
