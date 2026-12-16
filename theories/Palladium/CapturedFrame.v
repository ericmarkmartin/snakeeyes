From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionLower ExpressionInterop ExpressionFrame FrameCheck FrameChecked
  CapturedArguments.

(* A transparent adapter, parameterized by its code identity, environment
   and positional arity. The constant pool holds the captured callable
   followed by its prefix, one root for every occurrence. *)
Definition captured_body {Name Id} code (params : list Name) (fn : Id) prefix :=
  Body code params (Pools (fn :: prefix) [])
    (Expr.Return (Expr.Call (Expr.Constant 0) (captured_arguments 1 (length prefix) params))).

Section Adapter.
  Context `{EqDecision Name} {Id : Type}.
  Variable code : Id.
  Variable params : list Name.
  Variable fn : Id.
  Variable prefix : list Id.
  Local Notation body := (captured_body code params fn prefix).
  Local Notation table := (body_pool body).

  Lemma captured_roots : body_roots body = code :: fn :: prefix.
  Proof. by rewrite /body_roots /pool_roots /= app_nil_r. Qed.

  Lemma captured_check argc :
    check_frame body argc = true <-> NoDup params ∧ argc = length params.
  Proof.
    rewrite /check_frame. change (formals body) with params.
    case_decide as Hvalid; last by naive_solver.
    destruct (emit_captured params (S (length prefix)) 0 1 (length prefix) (proj1 Hvalid)
      ltac:(lia)) as [args Hargs].
    cbn [captured_body body_layout formals body_pool body_statement
         lower_return emit_expression constant_count constants name_literals length].
    rewrite Hargs. cbn [join_code call_fragment]. rewrite captured_fragment. done.
  Qed.

  Context {W : Type}.
  Variable api : expression_runtime W Id.

  Lemma captured_evaluate xs mode w post :
    NoDup params -> length xs = length params ->
    (evaluate_return api table (body_locals body xs) mode (body_statement body) w post <->
     observe_effect mode (call_object api fn (prefix ++ xs)) w
       (λ v, post (Returned (ObjectValue v))) (λ e, post (Raised e))).
  Proof.
    intros Hdup Hlen.
    cbn [body_statement captured_body evaluate_return evaluate followed body_pool
         constants lookup list_lookup fmap option_fmap option_effect].
    rewrite observe_success. unfold followed.
    rewrite (captured_values api table (body_locals body xs) params xs 1 prefix mode w _ _
      (supplied_parameters _ _ Hdup Hlen) eq_refl).
    rewrite /call_effect as_objects_values.
    exact (observe_lift ObjectValue (call_object api fn (prefix ++ xs)) mode w
      (λ v, post (Returned v)) (λ e, post (Raised e))).
  Qed.

  (* The expanded call has the same complete outcomes, including the
     exact successor world of a nested call that mutated and raised. *)
  Theorem captured_execution xs w out after :
    NoDup params -> length xs = length params ->
    (frame_execution body api xs w out after <->
     call_object api fn (prefix ++ xs) w out after).
  Proof.
    intros Hdup Hlen.
    destruct (proj1 (check_frame_iff body xs) (proj2 (captured_check _) (conj Hdup Hlen)))
      as [(instructions & Hlower) _].
    rewrite (frame_execution_source _ _ _ _ _ _ _ Hlower).
    rewrite (captured_evaluate _ _ _ _ Hdup Hlen).
    split.
    - intros ([v|e] & next & Hrun & Hpost); destruct out; simpl in Hpost;
        destruct Hpost as [Heq Hstate]; simplify_eq; done.
    - intros Hrun. exists out, after. split; first done. by destruct out.
  Qed.
End Adapter.

(* Captures and explicit inputs can all alias the same object. *)
Example captured_same {W Id} (api : expression_runtime W Id) (f code : Id) w r u :
  frame_execution (captured_body code [0;1] f [f;f]) api [f;f] w r u <->
  call_object api f [f;f;f;f] w r u.
Proof.
  apply (captured_execution code [0;1] f [f;f] api [f;f]); last done.
  by rewrite !NoDup_cons !elem_of_cons !elem_of_nil; split;
    [naive_solver|split; [naive_solver|constructor]].
Qed.
