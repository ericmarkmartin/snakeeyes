From Stdlib Require Import ssreflect.
From stdpp Require Import countable list.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager Attributes
  ExceptionStack Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import ManagerStack ManagerSimple.

(* The binding can store extra information about a step, e.g. an
   unchanged second component. The condition constrains the
   manager's own primitives. A nested call can update that component. *)
Section Extension.
  Context {W V Slot : Type} `{Countable Id}.
  Variable view : V -> W.
  Variable steady : V -> V -> Prop.
  Variable config : manager_services W Id Slot.
  Local Notation attrs := (special_methods config).

  Definition overlay_method_table : attribute_model V Id Slot Id := {|
    graph := λ v, graph attrs (view v);
    ancestors := λ v, ancestors attrs (view v);
    descriptor := λ v, descriptor attrs (view v);
    plain_name := λ v, plain_name attrs (view v);
    invoke_get := λ g d x v r t, invoke_get attrs g d x (view v) r (view t) ∧ steady v t;
    invoke_set := λ g d x obj v r t, invoke_set attrs g d x obj (view v) r (view t) ∧ steady v t;
    no_field := λ x name v e t, no_field attrs x name (view v) e (view t) ∧ steady v t;
    change_field := λ x key obj v r t,
      change_field attrs x key obj (view v) r (view t) ∧ steady v t;
    drop_replaced := λ x v t, drop_replaced attrs x (view v) (view t) ∧ steady v t;
    general_read := λ x name v r t, general_read attrs x name (view v) r (view t) ∧ steady v t;
    general_write := λ x name obj v r t,
      general_write attrs x name obj (view v) r (view t) ∧ steady v t
  |}.

  Definition overlay_manager := ManagerServices overlay_method_table
    (λ which x v, missing_error config which x (view v)) (none_value config)
    (λ v, error_class config (view v)) (λ v, error_trace config (view v))
    (λ e obj v r t, exit_verdict config e obj (view v) r (view t) ∧ steady v t).

  Lemma overlay_direct : no_binding_needed config -> no_binding_needed overlay_manager.
  Proof. intros Hbare which x v. exact (Hbare which x (view v)). Qed.

  Lemma overlay_verdict heap :
    (∀ v, steady v v) -> (∀ v t, steady v t -> view t = view v -> t = v) ->
    verdict_ready config heap -> verdict_ready overlay_manager (λ v, heap (view v)).
  Proof.
    intros Hrefl Hsame Hready e obj v Hlive.
    destruct (Hready e obj (view v) Hlive) as [[r [u Hrun]] Hall].
    split.
    - destruct (Hall _ _ Hrun) as [-> _]. exists r,v. split; first done. apply Hrefl.
    - intros answer t [Hverdict Hsteady].
      destruct (Hall _ _ Hverdict) as [Hu Herr]. split; last done. by apply Hsame.
  Qed.

  Context {F N C K F' N' C' K' : Type}.
  Variable p : handler_stack Id -> procedures W Id Id F N C K.
  Variable q : handler_stack Id -> procedures V Id Id F' N' C' K'.
  Variable s : handler_stack Id.
  Local Notation base := (stack_context p s config).
  Local Notation ext := (stack_context q s overlay_manager).

  Lemma overlay_lookup which x v r t :
    bind_method ext which x v r t ->
    bind_method base which x (view v) r (view t) ∧ (t = v ∨ steady v t).
  Proof.
    unfold bind_method.
    cbn [methods missing_method stack_context overlay_manager special_methods
      missing_error overlay_method_table graph ancestors descriptor invoke_get].
    destruct (class_field _ _ _ _); [destruct (getter _)|]; naive_solver.
  Qed.

  Lemma overlay_arguments (r : api_result Id Id) v :
    exit_args ext v r = exit_args base (view v) r.
  Proof. by destruct r. Qed.
End Extension.
