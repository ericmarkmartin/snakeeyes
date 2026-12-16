From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionLower ExpressionRuns ExpressionFrame OperandSort ExpressionSort SortOperands
  SortProgress.

(* A source user sees one Return form for either sort. A Python
   dispatch entry has the additional requirement of an object result. *)
Definition analyze_return `{EqDecision Name} {Id} (table : pools Id)
    (locals : list (Name * datum Id)) statement :=
  match statement with
  | Expr.Return e =>
      lower_return (frame_layout table locals) statement ≫= λ code,
      expression_sort (sort_environment locals) e ≫= λ s, Some (s,code)
  end.

Definition analyze_frame `{EqDecision Name} {Id} (body : expression_body Name Id) argc :=
  let scope := SortLayout (replicate argc RefSort)
    (length (constants (body_pool body))) (length (name_literals (body_pool body))) in
  if bool_decide (NoDup (formals body) ∧ argc = length (formals body)) then
    lower_return (body_layout body) (body_statement body) ≫= λ code,
    match check_result scope code with Some RefSort => Some code | _ => None end
  else None.

Lemma analyze_return_iff `{EqDecision Name} {Id} (table : pools Id)
    (locals : list (Name * datum Id)) statement s code :
  analyze_return table locals statement = Some (s,code) <->
  lower_return (frame_layout table locals) statement = Some code ∧
  check_result (runtime_layout table locals.*2) code = Some s.
Proof.
  destruct statement as [e]. unfold analyze_return.
  destruct (lower_return _ _) as [instructions|] eqn:H; last naive_solver.
  rewrite -(return_sort_agrees _ _ _ _ H). cbn [mbind option_bind].
  split.
  - destruct (check_result (runtime_layout table locals.*2) instructions) as [k|] eqn:Hk;
      last done. by intros [= <- <-].
  - intros [[= <-] Hk]. by rewrite Hk.
Qed.

Lemma body_input_sorts {Id} (xs : list Id) :
  sort_of <$> body_inputs xs = replicate (length xs) RefSort.
Proof. induction xs; first done. by rewrite /body_inputs !fmap_cons IHxs. Qed.

Lemma analyze_frame_iff `{EqDecision Name} {Id} (body : expression_body Name Id) xs code :
  analyze_frame body (length xs) = Some code <->
  lower_frame body xs = Some code ∧
  check_result (runtime_layout (body_pool body) (body_inputs xs)) code = Some RefSort.
Proof.
  unfold analyze_frame, lower_frame, runtime_layout. rewrite body_input_sorts.
  case_bool_decide; case_decide; try naive_solver.
  destruct (lower_return _ _) as [instructions|]; last naive_solver.
  cbn [mbind option_bind]. split.
  - destruct (check_result _ instructions) as [[]|] eqn:Hk; try done.
    by intros [= <-].
  - intros [[= <-] Hk]. by rewrite Hk.
Qed.

Lemma analyze_frame_return `{EqDecision Name} {Id} (body : expression_body Name Id) xs code :
  analyze_frame body (length xs) = Some code <->
    NoDup (formals body) ∧ length xs = length (formals body) ∧
    analyze_return (body_pool body) (body_locals body xs) (body_statement body) =
      Some (RefSort,code).
Proof.
  rewrite analyze_frame_iff analyze_return_iff. split.
  - intros [Hlower Hsort].
    destruct (lower_frame_valid _ _ _ Hlower) as (Hdup & Hlen & _ & Hinputs & Hcode).
    by rewrite Hinputs.
  - intros (Hdup & Hlen & Hcode & Hsort).
    have Hargs : length (body_inputs xs) = length (formals body)
      by rewrite /body_inputs length_fmap.
    rewrite /body_locals snd_zip // in Hsort; last lia. split; last done.
    unfold lower_frame. rewrite decide_True; last done.
    by rewrite /frame_layout /body_locals fst_zip in Hcode; last lia.
Qed.

Definition sort_conditions {Id} (table : pools Id) inputs s (p : expression_process Id) :=
  match p with
  | Evaluating stack (op::_) => index_valid table inputs op ∧ operand_shape op stack
  | Evaluating stack [] => ∃ v, stack = [v] ∧ sort_of v = s
  | Complete out => result_has_sort s out
  end.

Section Results.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable statement : Expr.statement Name.
  Variable s : operand_sort.
  Variable code : list instruction.
  Hypothesis Hcheck : analyze_return table locals statement = Some (s,code).

  (* Every prefix, including one ending at a blocked runtime action.
     This is a structural guarantee. The runtime must still justify
     the services used by the expression. *)
  Theorem checked_prefix w n p σ :
    nsteps (Λ:=expression_machine api table locals.*2) n
      ([Evaluating [] code],(w,None)) [] ([p],σ) ->
    sort_conditions table locals.*2 s p.
  Proof.
    intros Hrun. apply analyze_return_iff in Hcheck as [_ Hsort].
    apply check_result_iff in Hsort.
    have Hp := sorted_prefix api table locals.*2 s (Evaluating [] code) _ _ _ _ Hsort Hrun.
    destruct p as [stack [|op rest]|out]; last done.
    - destruct stack as [|v [|y ys]]; try done. exists v. by injection Hp.
    - cbn [sorted_process inspect_code] in Hp.
      destruct (inspect_op _ _ _) as [next|] eqn:Hstep; last done.
      by eapply checked_operands.
  Qed.

  Corollary checked_return_value w r after :
    evaluate_return api table locals Possible statement w
      (λ out u, out = r ∧ (u,pending out) = (after,pending r)) ->
    result_has_sort s r.
  Proof.
    intros H. destruct (proj1 (analyze_return_iff _ _ _ _ _) Hcheck) as [Hlower _].
    apply (lower_return_possible _ _ _ _ _ Hlower) in H as [n Hrun].
    exact (checked_prefix _ _ _ _ Hrun).
  Qed.
End Results.
