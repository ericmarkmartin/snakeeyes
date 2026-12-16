From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Palladium Require Import Lowering Expression ExpressionFrame ExpressionLower
  OperandSort SortCheck Statements.

Section Object.
  Context `{EqDecision Name} {Id : Type}.
  Variable table : pools Id.
  Variable names : list Name.

  (* The local vector contains object references. Temporaries inside
     a checked expression may also be machine scalars. *)
  Definition object_code result :=
    let shape := Layout names (length (constants table)) (length (name_literals table)) in
    let scope := SortLayout (replicate (length names) RefSort)
      (length (constants table)) (length (name_literals table)) in
    lower_return shape result ≫= λ code,
      match check_result scope code with Some RefSort => Some code | _ => None end.

  Lemma object_code_valid result code (xs : list Id) :
    length xs = length names -> object_code result = Some code ->
    let locals := zip names (body_inputs xs) in
    locals.*2 = body_inputs xs ∧
    lower_return (frame_layout table locals) result = Some code ∧
    check_result (runtime_layout table (body_inputs xs)) code = Some RefSort.
  Proof.
    intros Hlen Hout locals.
    have Hargs : length (body_inputs xs) = length names by rewrite /body_inputs length_fmap.
    rewrite /locals /frame_layout fst_zip ?snd_zip; try lia.
    rewrite /runtime_layout body_input_sorts Hlen.
    rewrite /object_code bind_Some in Hout.
    destruct Hout as (ops & Hlower & Htest).
    destruct (check_result _ ops) as [[|]|] eqn:Hs; by simplify_eq.
  Qed.
End Object.

Section Check.
  Context `{EqDecision Name} {Id : Type}.
  Variable table : pools Id.

  (* Both continuations use the entered slot. Inner targets are not
     presumed to become available in an outer continuation because
     their entry might have failed. Assignments to existing names
     remain visible by explicit write-back. *)
  Fixpoint check_statement names (s : Stmt.statement Name) : option Stmt.code :=
    match s with
    | Stmt.Raise => Some Stmt.Propagate
    | Stmt.End result => Stmt.Finish <$> object_code table names result
    | Stmt.With operand name suite next =>
        object_code table names (Expr.Return operand) ≫= λ header,
        check_statement (name::names) suite ≫= λ body,
        Stmt.Manage header (resolve name names) body <$> check_statement (name::names) next
    | Stmt.Attempt suite handler =>
        check_statement names suite ≫= λ body,
          Stmt.Handle body <$> check_statement names handler
    | Stmt.Finally suite cleanup =>
        check_statement names suite ≫= λ body,
          Stmt.Ensure (Stmt.mode cleanup) body <$>
            match cleanup with
            | Stmt.Run e => Stmt.Finish <$> object_code table names (Expr.Return e)
            | Stmt.Exit tail => check_statement names tail
            end
    end.

  Lemma check_finally names suite clause code :
    check_statement names (Stmt.Finally suite clause) = Some code <->
    ∃ body cleanup, code = Stmt.Ensure (Stmt.mode clause) body cleanup ∧
      check_statement names suite = Some body ∧
      check_statement names (Stmt.tail clause) = Some cleanup.
  Proof.
    have He : check_statement names (Stmt.Finally suite clause) =
        (check_statement names suite ≫= λ body,
          Stmt.Ensure (Stmt.mode clause) body <$> check_statement names (Stmt.tail clause))
      by destruct clause.
    rewrite He bind_Some. split.
    - intros (body & Hb & Hrest).
      apply fmap_Some in Hrest as (cleanup & Hc & ->). by exists body,cleanup.
    - intros (body & cleanup & -> & Hb & Hc). exists body. by rewrite Hc.
  Qed.

  Lemma check_attempt names suite handler code :
    check_statement names (Stmt.Attempt suite handler) = Some code <->
    ∃ body recover, code = Stmt.Handle body recover ∧
      check_statement names suite = Some body ∧ check_statement names handler = Some recover.
  Proof.
    cbn [check_statement]. rewrite bind_Some. split.
    - intros (body & Hb & Hrest).
      apply fmap_Some in Hrest as (recover & Hr & ->). by exists body,recover.
    - intros (body & recover & -> & Hb & Hr). exists body. by rewrite Hr.
  Qed.

  Lemma check_manager_statement names operand name suite next code :
    check_statement names (Stmt.With operand name suite next) = Some code <->
    ∃ header body follow, code = Stmt.Manage header (resolve name names) body follow ∧
      object_code table names (Expr.Return operand) = Some header ∧
      check_statement (name::names) suite = Some body ∧
      check_statement (name::names) next = Some follow.
  Proof.
    cbn [check_statement]. rewrite bind_Some. split.
    - intros (header & Hh & Hrest). apply bind_Some in Hrest as (body & Hb & Hrest).
      apply fmap_Some in Hrest as (follow & Hn & ->). by exists header,body,follow.
    - intros (header & body & follow & -> & Hh & Hb & Hn).
      exists header. by rewrite Hb Hn.
  Qed.

  Definition check_parameters names argc (s : Stmt.statement Name) :=
    if bool_decide (NoDup names ∧ argc = length names)
    then check_statement names s else None.

  Lemma parameters_valid names argc s code :
    check_parameters names argc s = Some code <->
      NoDup names ∧ argc = length names ∧ check_statement names s = Some code.
  Proof. rewrite /check_parameters. case_bool_decide; naive_solver. Qed.
End Check.
