From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Named Lowering Expression ExpressionEval ExpressionFrame
  ExpressionMachine ExpressionLower ExpressionRename StatementSlots StatementAssign StatementCheck.

(* A frontend can suggest fresh names whose values need not be
   retained. Suppressing a write to an existing local would reveal a
   stale value. The checker will also reject any read of an omitted
   fresh slot, even inside an argument or attribute expression. *)
Definition slot_for `{EqDecision Name} (omit names : list Name) (name : Name) :=
  if bool_decide (name ∈ omit ∧ resolve name names = None)
  then LocalStore.Discard else LocalStore.Save name.

Section Local.
  Context `{EqDecision Name} {Id : Type}.
  Local Notation scope names xs := (zip names (body_inputs xs)).
  Implicit Types (env : list (Name * datum Id)) (names : list Name)
    (xs : list Id) (name x : Name) (v : Id).

  (* A lexical environment may retain shadowed copies of any local.
     Agreement is needed only for names the compact code can read. *)
  Definition same_locals env names xs :=
    length xs = length names ∧ ∀ x i, resolve x names = Some i -> fetch x (scope names xs) = fetch x env.

  Lemma initial_locals names xs :
    length xs = length names -> same_locals (scope names xs) names xs.
  Proof. by split. Qed.

  Lemma overwrite_local name names xs i v :
    length xs = length names -> resolve name names = Some i -> ∀ x,
    fetch x (scope names (<[i:=v]> xs)) =
    fetch x ((name,ObjectValue v) :: scope names xs).
  Proof.
    induction names as [|y names IH] in xs,i |- *; destruct xs as [|u xs]; try discriminate.
    intros [= Hlen]. cbn [resolve]. case_decide as E.
    - subst y. intros [= <-] x. simpl. by case_decide.
    - intros (j & Hj & ->)%fmap_Some x. specialize (IH xs j Hlen Hj x).
      cbn [body_inputs fmap list_fmap map zip zip_with fetch insert list_insert] in IH |- *.
      destruct (decide (x = y)) as [->|Hne]; last done.
      by case_decide.
  Qed.

  Local Notation target name := (LocalStore.Save name).
  Local Notation next name names := (LocalStore.after_names (target name) names).
  Local Notation write name names := (LocalStore.values (LocalStore.locate (target name) names)).

  Lemma after_store env names xs name v :
    same_locals env names xs ->
    same_locals ((name,ObjectValue v)::env) (next name names) (write name names v xs).
  Proof.
    intros [Hlen Henv]. split; first by apply LocalStore.length_after.
    intros x j. cbn [LocalStore.locate LocalStore.after_names LocalStore.values].
    destruct (resolve name names) as [i|] eqn:Hi.
    - have Hbound := resolve_bound _ _ _ Hi. rewrite -Hlen in Hbound.
      destruct (lookup_lt_is_Some_2 _ _ Hbound) as [old Hold].
      rewrite /LocalStore.values /LocalStore.update (write_back_at _ _ _ _ Hold).
      rewrite /= (overwrite_local _ _ _ _ _ Hlen Hi).
      simpl. intros Hj. by rewrite (Henv x j Hj).
    - simpl. case_decide; first done.
      intros (k & Hk & _)%fmap_Some. by rewrite (Henv x k Hk).
  Qed.

  Lemma after_slot omit env names xs name v :
    same_locals env names xs ->
    let dest := slot_for omit names name in
    same_locals ((name,ObjectValue v)::env) (LocalStore.after_names dest names)
      (LocalStore.values (LocalStore.locate dest names) v xs).
  Proof.
    intros Henv. unfold slot_for. case_bool_decide as Homit; last by apply after_store.
    destruct Henv as [Hlen Henv]. split; first done. intros x i Hi.
    cbn [fetch]. case_decide as Hx; last by apply (Henv _ i).
    subst x. by rewrite (proj2 Homit) in Hi.
  Qed.
End Local.

Section Agreement.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable mode : observation.
  Variable env : list (Name * datum Id).
  Variable names : list Name.
  Variable xs : list Id.
  Hypothesis Henv : same_locals env names xs.
  Local Notation slots := (zip names (body_inputs xs)).
  Local Notation source := (evaluate api table env mode).
  Local Notation packed := (evaluate api table slots mode).
  Local Notation emit := (emit_expression
    (Layout names (length (constants table)) (length (name_literals table)))).

  Definition reads_same e :=
    ∀ code, emit e = Some code -> evaluations_agree (source e) (packed e).

  Lemma arguments_same args :
    Forall reads_same args -> ∀ code, emit_each emit args = Some code ->
    evaluations_agree (evaluate_all source args) (evaluate_all packed args).
  Proof.
    induction 1 as [|a args Hhead _ IH]; intros code Hcode; first done.
    apply join_code_result in Hcode as (first & rest & Hfirst & Hrest & _).
    cbn [evaluate_all]. apply followed_agrees;
      [apply evaluate_continues|exact (Hhead _ Hfirst)|].
    intros v. apply followed_agrees; last done.
    - apply all_continue, Forall_forall. intros. apply evaluate_continues.
    - exact (IH _ Hrest).
  Qed.

  Lemma stored_reads e : reads_same e.
  Proof.
    induction e as [name|i|i|i|x key IHx IHkey|f args IHf IHargs|z|x IH|x IH]
      using Expr.expression_induction;
      intros code Hcode; cbn [emit_expression] in Hcode; cbn [evaluate]; try done.
    - apply fmap_Some in Hcode as (i & Hi & _). by rewrite (proj2 Henv name i Hi).
    - apply join_code_result in Hcode as (a & b & Ha & Hb & _).
      apply join_code_result in Hb as (c & d & Hc & _).
      apply followed_agrees; [apply evaluate_continues|exact (IHx _ Ha)|].
      intros v. apply followed_agrees; [apply evaluate_continues|exact (IHkey _ Hc)|done].
    - apply join_code_result in Hcode as (a & b & Ha & Hb & _).
      apply join_code_result in Hb as (c & d & Hc & _).
      apply followed_agrees; [apply evaluate_continues|exact (IHf _ Ha)|].
      intros v. apply followed_agrees; last done.
      + apply all_continue, Forall_forall. intros. apply evaluate_continues.
      + exact (arguments_same _ IHargs _ Hc).
    - apply join_code_result in Hcode as (a & b & Ha & _).
      apply followed_agrees; [apply evaluate_continues|exact (IH _ Ha)|done].
    - apply join_code_result in Hcode as (a & b & Ha & _).
      apply followed_agrees; [apply evaluate_continues|exact (IH _ Ha)|done].
  Qed.

  Lemma same_return stmt code w post :
    object_code table names stmt = Some code ->
    (evaluate_return api table env mode stmt w post <->
      evaluate_return api table slots mode stmt w post).
  Proof.
    destruct stmt as [e]. rewrite /object_code bind_Some.
    intros (ops & Hemit & _). apply (stored_reads e _ Hemit).
  Qed.
End Agreement.
