From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CodeNames.
From SnakeEyes.Palladium Require Import Named Lowering Expression ExpressionEval
  ExpressionMachine ExpressionLower.

(* The continuation sees a stack after every completed instruction.
   An exceptional operation bypasses the remaining instructions. *)
Section Stack.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable mode : observation.
  Local Notation values := (list (datum Id)).

  Fixpoint stack_eval (code : list instruction) (stack : values) : evaluation W Id values :=
    match code with
    | [] => λ w k _, k stack w
    | op :: rest => followed (observe_effect mode (instruction_effect api table inputs op stack))
        (λ v, stack_eval rest (v :: drop (arity op) stack))
    end.

  Definition stack_return code stack w (post : expression_result Id -> W -> Prop) :=
    stack_eval code stack w
      (λ vs after, match vs with [v] => post (Returned v) after | _ => False end)
      (λ e, post (Raised e)).

  Lemma stack_arguments op args stack body w k fail :
    arity op = length args ->
    (stack_eval (op :: body) (rev args ++ stack) w k fail <->
      observe_effect mode (perform api table inputs op args) w
        (λ v after, stack_eval body (v :: stack) after k fail) fail).
  Proof.
    intros Hn. destruct (instruction_inputs api table inputs op args stack Hn) as [Hop Hdrop].
    by rewrite /stack_eval -/stack_eval /followed Hop Hdrop.
  Qed.
End Stack.

(* Argument evaluation never changes arity, even if a call in the
   argument list replaces a global or changes another operand. *)
Lemma arguments_continue {W A V Id} (eval : A -> evaluation W Id V) args :
  Forall (λ e, continues (eval e)) args ->
  ∀ w k k' fail, (∀ vs after, length vs = length args -> k vs after <-> k' vs after) ->
    (evaluate_all eval args w k fail <-> evaluate_all eval args w k' fail).
Proof.
  induction 1 as [|e args Hhead _ IH]; intros w k k' fail H.
  - by apply H.
  - apply Hhead. intros v mid. apply IH. intros vs after Hn.
    apply H. simpl. congruence.
Qed.

Section Compiler.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable mode : observation.
  Local Notation scope := (frame_layout table locals).
  Local Notation source := (evaluate api table locals mode).
  Local Notation target := (stack_eval api table locals.*2 mode).
  Local Notation emit := (emit_expression scope).
  Local Notation compile := (emit_each emit).
  Local Notation step := (stack_arguments api table locals.*2 mode).

  Definition emits_one e :=
    ∀ code, emit e = Some code -> ∀ stack rest w k fail,
      target (code ++ rest) stack w k fail <->
      source e w (λ v after, target rest (v :: stack) after k fail) fail.

  Lemma emits_many args :
    Forall emits_one args -> ∀ code, compile args = Some code -> ∀ stack rest w k fail,
      target (code ++ rest) stack w k fail <->
        evaluate_all source args w (λ vs after, target rest (rev vs ++ stack) after k fail) fail.
  Proof.
    induction 1 as [|e args Hhead _ IH]; intros code Hcode stack rest w k fail.
    - by injection Hcode as <-.
    - apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      rewrite -app_assoc (Hhead _ Ha). apply evaluate_continues. intros v mid.
      rewrite (IH _ Hb). apply all_continue.
      + apply Forall_forall. intros. apply evaluate_continues.
      + intros vs after. cbn [rev followed]. by rewrite -app_assoc.
  Qed.

  (* The stack and the suffix are arbitrary. The result therefore
     composes when the source expression occurs inside any other
     expression, including a callee or a later argument. *)
  Theorem emit_correct e : emits_one e.
  Proof.
    induction e as [name|i|i|i|x name IHx IHname|f args IHf IHargs|z|x IH|x IH]
      using Expr.expression_induction;
      intros code Hcode stack rest w k fail; cbn [emit_expression] in Hcode; cbn [evaluate followed].
    - apply fmap_Some in Hcode as (i & Hi & ->).
      cbn [evaluate]. rewrite (resolve_fetch name locals i Hi). done.
    - destruct (Nat.ltb _ _) eqn:Hok; [by injection Hcode as <-|discriminate].
    - destruct (Nat.ltb _ _) eqn:Hok; [by injection Hcode as <-|discriminate].
    - destruct (Nat.ltb _ _) eqn:Hok; [by injection Hcode as <-|discriminate].
    - apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
      rewrite -!app_assoc (IHx _ Ha). apply evaluate_continues. intros v mid.
      rewrite (IHname _ Hc). apply evaluate_continues. by intros key after.
    - apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
      rewrite -!app_assoc (IHf _ Ha). apply evaluate_continues. intros fn mid.
      rewrite (emits_many _ IHargs _ Hc). apply arguments_continue.
      + apply Forall_forall. intros. apply evaluate_continues.
      + intros vs after Hn.
        have Hstack : rev vs ++ fn :: stack = rev (fn :: vs) ++ stack
          by cbn [rev]; rewrite -app_assoc.
        rewrite Hstack. apply (step (InvokeObject (length args)) (fn :: vs)).
        simpl. congruence.
    - by injection Hcode as <-.
    - apply join_code_result in Hcode as (a & b & Ha & [= <-] & ->).
      rewrite -app_assoc (IH _ Ha). apply evaluate_continues. by intros v mid.
    - apply join_code_result in Hcode as (a & b & Ha & [= <-] & ->).
      rewrite -app_assoc (IH _ Ha). apply evaluate_continues. by intros v mid.
  Qed.

  Theorem compile_return s code w post :
    lower_return scope s = Some code ->
    (evaluate_return api table locals mode s w post <->
     stack_return api table locals.*2 mode code [] w post).
  Proof.
    destruct s as [e]. intros Hcode. rewrite /stack_return -(app_nil_r code).
    symmetry. by apply (emit_correct e code Hcode).
  Qed.
End Compiler.
