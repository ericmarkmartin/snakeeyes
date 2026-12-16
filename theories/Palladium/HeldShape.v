From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import CodeNames.
From SnakeEyes.Palladium Require Import Named Expression ExpressionLower ExpressionFrame
  ExpressionSort OperandSort Block BlockCheck StaticEval StaticBlock HeldLower.

(* A successful specialization also passes the ordinary block
   compiler. In particular it cannot change a scalar return into
   an object, nor load a missing name from the code object's tables. *)
Section Sorts.
  Context `{EqDecision Name} {Id : Type}.
  Implicit Types (env : Name -> option Id) (slots : list (Name * operand_sort)).

  Definition reference_env env slots :=
    ∀ name x, env name = Some x -> fetch name slots = Some RefSort.

  Lemma known_refs (names : list Name) (xs : list Id) :
    reference_env (CallPlan.known (zip names (body_inputs xs)))
      (parameter_sorts names (length xs)).
  Proof.
    intros name x. induction names as [|n names IH] in xs |- *;
      destruct xs as [|y xs]; try discriminate.
    cbn [length]. unfold CallPlan.known, parameter_sorts.
    cbn [body_inputs fmap list_fmap map zip zip_with fetch replicate].
    case_decide; first done. by apply IH.
  Qed.

  Variable table : pools Id.
  Local Notation nc := (length (constants table)).
  Local Notation nn := (length (name_literals table)).

  Lemma reference_capture env slots e x :
    reference_env env slots ->
    CallPlan.capture table env e = Some x -> static_eval nc nn slots e = Some RefSort.
  Proof.
    intros Henv. destruct e; try discriminate.
    - rewrite static_local. apply Henv.
    - cbn [CallPlan.capture]. intros Hx%lookup_lt_Some.
      unfold static_eval. cbn [emit_expression constant_count].
      by rewrite (proj2 (Nat.ltb_lt _ _) Hx).
    - cbn [CallPlan.capture]. intros Hx%lookup_lt_Some.
      rewrite /name_ids length_fmap in Hx. unfold static_eval.
      cbn [emit_expression name_count]. by rewrite (proj2 (Nat.ltb_lt _ _) Hx).
  Qed.

  Lemma reference_vector env slots args xs :
    reference_env env slots ->
    CallPlan.vector table env args = Some xs ->
    static_each nc nn slots args = Some (replicate (length args) RefSort).
  Proof.
    intros Henv. induction args as [|e args IH] in xs |- *; first done.
    cbn [CallPlan.vector]. intros (x & Hx & Hrest)%bind_Some.
    apply fmap_Some in Hrest as (ys & Hy & _).
    by rewrite static_cons (reference_capture _ _ _ _ Henv Hx) (IH _ Hy).
  Qed.

  Lemma reference_invocation env slots e req :
    reference_env env slots ->
    CallPlan.invocation table env e = Some req -> static_eval nc nn slots e = Some RefSort.
  Proof.
    intros Henv. destruct e; try discriminate. cbn [CallPlan.invocation].
    intros (f & Hf & Hargs)%bind_Some.
    apply fmap_Some in Hargs as (xs & Hxs & _).
    rewrite static_invoke (reference_capture _ _ _ _ Henv Hf)
      (reference_vector _ _ _ _ Henv Hxs).
    cbn [mbind option_bind]. unfold static_call, sort_result.
    by rewrite length_replicate bool_decide_true.
  Qed.

  Lemma reference_scan rule env slots bs stmt plan :
    reference_env env slots ->
    CallPlan.scan rule table env bs stmt = Some plan ->
    static_result nc nn bs slots stmt = Some RefSort.
  Proof.
    intros Henv. destruct stmt as [e].
    induction bs as [|[name rhs] more IH] in env,slots,Henv,plan |- *.
    - cbn [CallPlan.scan]. intros (x & Hx & _)%fmap_Some.
      exact (reference_capture _ _ _ _ Henv Hx).
    - cbn [CallPlan.scan]. intros (req & Hreq & Htail)%bind_Some.
      apply fmap_Some in Htail as (p & Hp & _).
      cbn [static_result static_bindings].
      rewrite (reference_invocation _ _ _ _ Henv Hreq).
      eapply IH; last done. intros n y. unfold CallPlan.update.
      cbn [fetch]. case_decide; first done. by apply Henv.
  Qed.
  Lemma reference_gather env slots bs stmt plan :
    reference_env env slots ->
    CallPlan.gather table env bs stmt = Some plan ->
    static_result nc nn bs slots stmt = Some RefSort.
  Proof. apply (reference_scan CallPlan.none). Qed.
End Sorts.

Theorem prepared_compiles `{EqDecision Name} {Id} rule (b : local_block Name Id) xs plan :
  CallPlan.prepare rule b xs = Some plan -> is_Some (object_block b (length xs)).
Proof.
  unfold CallPlan.prepare. case_bool_decide as Hparams; last done. intros Hplan.
  pose proof (static_block b (length xs)) as H. rewrite bool_decide_true in H; last done.
  rewrite (reference_scan _ _ _ _ _ _ _ (known_refs _ _) Hplan) in H.
  unfold object_block. destruct (analyze_block b (length xs)) as [[[|] code]|];
    try discriminate. by eexists.
Qed.

Theorem plan_compiles `{EqDecision Name} {Id} (b : local_block Name Id) xs plan :
  CallPlan.lower b xs = Some plan -> is_Some (object_block b (length xs)).
Proof. apply (prepared_compiles CallPlan.none). Qed.
