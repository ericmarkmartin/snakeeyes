From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Named Lowering Expression ExpressionMachine
  ExpressionLower OperandSort.

Definition sort_result op args out :=
  if bool_decide (args = expects op) then Some out else @None operand_sort.

Fixpoint sort_each {A} (infer : A -> option operand_sort) args :=
  match args with
  | [] => Some []
  | a::rest => infer a ≫= λ s, sort_each infer rest ≫= λ ss, Some (s::ss)
  end.

Lemma sort_each_length {A} (infer : A -> option operand_sort) args ss :
  sort_each infer args = Some ss -> length ss = length args.
Proof.
  induction args as [|a args IH] in ss |- *; first by intros [= <-].
  cbn [sort_each]. destruct (infer a) as [s|]; last done.
  destruct (sort_each infer args) as [rest|]; last done.
  intros [= <-]. cbn [length]. by rewrite IH.
Qed.

(* The source checks the object/scalar convention alone. Lowering is
   responsible for rejecting bad indices and unresolved local names.
   Neither check needs callable or descriptor identities. *)
Section Infer.
  Context `{EqDecision Name}.
  Variable locals : list (Name * operand_sort).

  Fixpoint expression_sort (e : Expr.expression Name) : option operand_sort :=
    match e with
    | Expr.Local x => fetch x locals
    | Expr.Constant _ | Expr.NameLiteral _ | Expr.Global _ => Some RefSort
    | Expr.GetAttr obj name =>
        expression_sort obj ≫= λ x, expression_sort name ≫= λ y,
        sort_result LookupAttribute [x;y] RefSort
    | Expr.Call callee args =>
        expression_sort callee ≫= λ f, sort_each expression_sort args ≫= λ xs,
        sort_result (InvokeObject (length args)) (f::xs) RefSort
    | Expr.Scalar _ => Some ScalarSort
    | Expr.RawLength obj =>
        expression_sort obj ≫= λ x, sort_result MeasureLength [x] ScalarSort
    | Expr.BoxInteger scalar =>
        expression_sort scalar ≫= λ n, sort_result MakeInteger [n] RefSort
    end.
End Infer.

Definition typed_layout {Name} (env : list (Name * operand_sort)) nc nn :=
  SortLayout env.*2 nc nn.

Lemma inspect_signature scope op args out stack :
  length args = arity op -> produces scope op = Some out ->
  inspect_code scope [op] (rev args ++ stack) =
    (λ s, s :: stack) <$> sort_result op args out.
Proof.
  intros Hlen Hout. cbn [inspect_code]. rewrite inspect_push // Hout /sort_result.
  by case_bool_decide.
Qed.

Section Agreement.
  Context `{EqDecision Name}.
  Variable env : list (Name * operand_sort).
  Variable nc nn : nat.
  Local Notation source := (expression_sort env).
  Local Notation scope := (typed_layout env nc nn).
  Local Notation inspect := (inspect_code scope).
  Local Notation emit := (emit_expression (Layout env.*1 nc nn)).

  Definition compiles_sort e :=
    ∀ code, emit e = Some code -> ∀ stack,
      inspect code stack = (λ s, s :: stack) <$> source e.

  Lemma compiled_arguments args :
    Forall compiles_sort args ->
    ∀ code, emit_each emit args = Some code -> ∀ stack,
      inspect code stack = (λ ss, rev ss ++ stack) <$> sort_each source args.
  Proof.
    induction 1 as [|arg args Harg _ IH]; intros code Hcode stack; first by injection Hcode as <-.
    apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
    rewrite inspect_append (Harg _ Ha). cbn [sort_each].
    destruct (source arg) as [s|]; last done. cbn [fmap option_fmap option_map mbind option_bind].
    rewrite (IH _ Hb). destruct (sort_each source args); last done.
    cbn [fmap option_fmap option_map mbind option_bind rev]. by rewrite -app_assoc.
  Qed.

  Theorem compiled_expression e : compiles_sort e.
  Proof.
    induction e as [name|i|i|i|x name IHx IHname|f args IHf IHargs|z|x IH|x IH]
      using Expr.expression_induction; intros code Hcode stack.
    - apply fmap_Some in Hcode as (i & Hi & ->).
      cbn [expression_sort]. rewrite (resolve_fetch _ _ _ Hi).
      cbn [inspect_code]. unfold inspect_op. cbn [arity expects produces typed_layout input_sorts].
      by destruct (env.*2 !! i).
    - cbn [emit_expression constant_count] in Hcode.
      destruct (Nat.ltb i nc) eqn:Hi; last done. injection Hcode as <-.
      cbn [inspect_code]. unfold inspect_op.
      cbn [produces typed_layout constant_slots]. by rewrite Hi.
    - cbn [emit_expression name_count] in Hcode.
      destruct (Nat.ltb i nn) eqn:Hi; last done. injection Hcode as <-.
      cbn [inspect_code]. unfold inspect_op.
      cbn [produces typed_layout name_slots]. by rewrite Hi.
    - cbn [emit_expression name_count] in Hcode.
      destruct (Nat.ltb i nn) eqn:Hi; last done. injection Hcode as <-.
      cbn [inspect_code]. unfold inspect_op.
      cbn [produces typed_layout name_slots]. by rewrite Hi.
    - apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
      rewrite inspect_append (IHx _ Ha). cbn [expression_sort].
      destruct (source x) as [u|]; last done. cbn [fmap option_fmap option_map mbind option_bind].
      rewrite inspect_append (IHname _ Hc). destruct (source name) as [v|]; last done.
      exact (inspect_signature scope LookupAttribute [u;v] RefSort stack eq_refl eq_refl).
    - apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
      rewrite inspect_append (IHf _ Ha). cbn [expression_sort].
      destruct (source f) as [k|]; last done. cbn [fmap option_fmap option_map mbind option_bind].
      rewrite inspect_append (compiled_arguments args IHargs _ Hc).
      destruct (sort_each source args) as [xs|] eqn:Hargs; last done.
      have Hlen : length (k::xs) = arity (InvokeObject (length args)).
      { cbn [arity length]. by rewrite (sort_each_length _ _ _ Hargs). }
      have H := inspect_signature scope (InvokeObject (length args)) (k::xs) RefSort
        stack Hlen eq_refl.
      cbn [rev] in H. by rewrite -app_assoc in H.
    - by injection Hcode as <-.
    - apply join_code_result in Hcode as (a & b & Ha & [= <-] & ->).
      rewrite inspect_append (IH _ Ha). cbn [expression_sort].
      destruct (source x) as [u|]; last done.
      exact (inspect_signature scope MeasureLength [u] ScalarSort stack eq_refl eq_refl).
    - apply join_code_result in Hcode as (a & b & Ha & [= <-] & ->).
      rewrite inspect_append (IH _ Ha). cbn [expression_sort].
      destruct (source x) as [u|]; last done.
      exact (inspect_signature scope MakeInteger [u] RefSort stack eq_refl eq_refl).
  Qed.
End Agreement.

Definition sort_environment {Name Id} (locals : list (Name * datum Id)) :=
  (λ p, (p.1,sort_of p.2)) <$> locals.

(* A frontend and a consumer of the emitted instructions agree, even
   when the expression uses a scalar where an object is required. *)
Theorem return_sort_agrees `{EqDecision Name} {Id} (table : pools Id)
    (locals : list (Name * datum Id)) e code :
  lower_return (frame_layout table locals) (Expr.Return e) = Some code ->
  check_result (runtime_layout table locals.*2) code =
    expression_sort (sort_environment locals) e.
Proof.
  intros Hcode.
  have Hnames : (sort_environment locals).*1 = locals.*1.
  { by rewrite /sort_environment -list_fmap_compose. }
  have Hsorts : (sort_environment locals).*2 = sort_of <$> locals.*2.
  { by rewrite /sort_environment -!list_fmap_compose. }
  pose proof (compiled_expression (sort_environment locals)
    (length (constants table)) (length (name_literals table)) e) as H.
  rewrite /compiles_sort Hnames /typed_layout Hsorts in H.
  rewrite /check_result /runtime_layout (H _ Hcode []).
  by destruct (expression_sort _ e).
Qed.
