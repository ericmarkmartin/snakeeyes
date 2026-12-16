From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionLower ExpressionCompiler ExpressionFrame ExpressionMachine ExpressionRuns
  OperandSort SortProgress SegmentEffect BlockProgress WithSource Statements StatementCheck.

(* An all-results observation requires progress at every instruction.
   The relation of completed executions alone cannot distinguish a
   stuck branch from an absent branch. *)
Section Coverage.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation run := (stack_return api table inputs).
  Local Notation exact_exit r t := (λ v u, v = r ∧ u = t).

  Lemma stack_required_cases code stack w (post : expression_result Id -> W -> Prop) :
    run Required code stack w post <->
    run Required code stack w (λ _ _, True) ∧
    (∀ r t, run Possible code stack w (exact_exit r t) -> post r t).
  Proof.
    induction code as [|op code IH] in stack,w |- *.
    - destruct stack as [|v [|y vs]]; try by split; [done|intros []].
      change (post (Returned v) w <-> True ∧
        ∀ r t, Returned v = r ∧ w = t -> post r t). naive_solver.
    - split.
      + intros [Hex Hall]. split.
        * split; first exact Hex. intros [v|e] mid Hrun; last done.
          exact (proj1 (proj1 (IH (v :: drop (arity op) stack) mid) (Hall (Returned v) mid Hrun))).
        * intros r t ([v|e] & mid & Hrun & Hrest).
          -- apply (proj2 (proj1 (IH (v :: drop (arity op) stack) mid) (Hall (Returned v) mid Hrun))).
             exact Hrest.
          -- destruct Hrest as [<- <-]. exact (Hall (Raised e) mid Hrun).
      + intros [[Hex Hsafe] Hpost]. split; first exact Hex. intros [v|e] mid Hrun.
        * apply (proj2 (IH (v :: drop (arity op) stack) mid)). split; first exact (Hsafe (Returned v) mid Hrun).
          intros r t Hrest. apply Hpost. by exists (Returned v),mid.
        * apply (Hpost (Raised e) mid). by exists (Raised e),mid.
  Qed.

  Lemma segment_required_cases code w (post : expression_result Id -> W -> Prop) :
    run Required code [] w post <->
    run Required code [] w (λ _ _, True) ∧
    (∀ r t, segment_effect api table inputs code w r t -> post r t).
  Proof.
    rewrite stack_required_cases. split; intros [Hready Hall]; split; try exact Hready.
    - intros r t Hr. apply Hall, segment_possible. by exists r,t.
    - intros r t Hr. apply segment_possible in Hr as (out & u & H & <- & <-). by apply Hall.
  Qed.
End Coverage.

Section Object.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable names : list Name.
  Variable stmt : Expr.statement Name.
  Variable xs : list Id.
  Local Notation locals := (zip names (body_inputs xs)).
  Local Notation source := (evaluate_return api table locals).
  Local Notation result := (statement_expression api table names stmt xs).
  Local Notation mask := (tagged_exit (Id:=Id) ObjectValue).
  Variable code : list instruction.
  Hypothesis Hlen : length xs = length names.
  Hypothesis Hcode : object_code table names stmt = Some code.

  Lemma checked_segment w r t :
    segment_effect api table (body_inputs xs) code w r t <->
    ∃ out, result w out t ∧ r = mask out.
  Proof.
    destruct (object_code_valid _ _ _ _ xs Hlen Hcode) as (Hinputs & Hlower & Hsort).
    have Hr out : result w out t <->
        segment_effect api table (body_inputs xs) code w (mask out) t.
    { rewrite /statement_expression /object_expression.
      rewrite (lower_return_possible _ _ _ _ _ Hlower) Hinputs. by destruct out. }
    split.
    - intros Hrun. have Htag := segment_sort _ _ _ _ _ _ _ _ Hsort Hrun.
      destruct r as [[x|z]|e].
      + exists (Returned x). split; last done. by apply Hr.
      + discriminate.
      + exists (Raised e). split; last done. by apply Hr.
    - intros (out & Hrun & ->). by apply Hr.
  Qed.

  Theorem checked_possible w post :
    source Possible stmt w post <->
    ∃ out t, result w out t ∧ post (mask out) t.
  Proof.
    destruct (object_code_valid _ _ _ _ xs Hlen Hcode) as (Hinputs & Hlower & _).
    rewrite (compile_return _ _ _ _ _ _ _ _ Hlower) Hinputs segment_possible.
    split.
    - intros (r & t & H & Hpost). apply checked_segment in H as (out & Hrun & ->).
      by exists out,t.
    - intros (out & t & H & Hpost). exists (mask out),t. split; last done.
      apply checked_segment. by exists out.
  Qed.

  Theorem checked_required w post :
    source Required stmt w post <->
    source Required stmt w (λ _ _, True) ∧
    (∀ out t, result w out t -> post (mask out) t).
  Proof.
    destruct (object_code_valid _ _ _ _ xs Hlen Hcode) as (Hinputs & Hlower & _).
    rewrite !(compile_return _ _ _ _ _ _ _ _ Hlower) Hinputs segment_required_cases.
    split; intros [Hready Hall]; split; try exact Hready.
    - intros out t Hrun. apply Hall, checked_segment. by exists out.
    - intros r t H. apply checked_segment in H as (out & Hrun & ->). by apply Hall.
  Qed.
End Object.
