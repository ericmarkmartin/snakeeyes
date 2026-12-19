From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeClosed NativeWitness NativeSegment
  NativeMemory NativeOperators NativeFrameCheck NativeExtension.

(* The expression checker delegates nested calls to the statement
   checker. The continuation includes all the remaining arguments. *)
Definition next_expr (run : expr_runner) (body : stmt_runner) : expr_runner.
Proof.
  intros e σ slots.
  destruct e as [x|v|op ot e|op ot ot' e e'| |o ot mc e| |f es| |ot e et ef| |e|];
    [exact Rejected| | | |exact Rejected| |exact Rejected| |exact Rejected| |
      exact Rejected| |exact Rejected].
  - exact (Accepted (Answer v σ slots) (stable_stay _ _)).
  - destruct (run e σ slots) as [r Hr|]; last exact Rejected.
    destruct (unary op ot r.(final) r.(output)) as [v Hv|]; last exact Rejected.
    refine (resume (stable_inside (ExprCtx (UnOpCtx op ot)) _ _ _ _ Hr)
      (Accepted (Answer v r.(final) r.(unused)) _)).
    apply (stable_expression (UnOp op ot (Val r.(output)))). intros fs extra. by apply UnOpS.
  - destruct (run e σ slots) as [x Hx|]; last exact Rejected.
    destruct (run e' x.(final) x.(unused)) as [y Hy|]; last exact Rejected.
    destruct (binary op ot ot' y.(final) x.(output) y.(output)) as [v Hv|]; last exact Rejected.
    refine (resume (stable_inside (ExprCtx (BinOpLCtx op ot ot' (to_rtexpr e'))) _ _ _ _ Hx)
      (resume (stable_inside (ExprCtx (BinOpRCtx op ot ot' x.(output))) _ _ _ _ Hy)
      (Accepted (Answer v y.(final) y.(unused)) _))).
    apply (stable_expression (BinOp op ot ot' (Val x.(output)) (Val y.(output)))). intros fs extra. by apply BinOpS.
  - destruct o; [exact Rejected| |exact Rejected].
    destruct (run e σ slots) as [r Hr|]; last exact Rejected.
    exact (resume (stable_inside (ExprCtx (DerefCtx Na1Ord ot mc)) _ _ _ _ Hr)
      (read_value ot mc r.(output) r.(final) r.(unused))).
  - destruct (run f σ slots) as [fn Hf|]; last exact Rejected.
    destruct (check_arguments run fn.(output) [] es fn.(final) fn.(unused))
      as [args Ha|]; last exact Rejected.
    destruct (check_entry fn.(output) args.(output) args.(final) args.(unused))
      as [frame Hentry|]; last exact Rejected.
    exact (resume (stable_inside (ExprCtx (CallLCtx (to_rtexpr <$> es))) _ _ _ _ Hf)
      (resume Ha (resume Hentry (body frame.(output) (Goto frame.(output).(rf_fn).(f_init))
        frame.(final) frame.(unused))))).
  - destruct (run e σ slots) as [r Hr|]; last exact Rejected.
    destruct (branch ot r.(output) r.(final).(st_heap)) as [b Hb|]; last exact Rejected.
    refine (resume (stable_inside (ExprCtx (IfECtx ot et ef)) _ _ _ _ Hr)
      (resume _ (run (if b then et else ef) r.(final) r.(unused)))).
    apply (stable_expression (IfE ot (Val r.(output)) et ef)). intros fs extra. destruct b;
      [exact (IfES _ _ et ef true (with_caller (table_state r.(final) fs) extra) (Hb extra))|
       exact (IfES _ _ et ef false (with_caller (table_state r.(final) fs) extra) (Hb extra))].
  - destruct (run e σ slots) as [r Hr|]; last exact Rejected.
    refine (resume (stable_inside (ExprCtx SkipECtx) _ _ _ _ Hr) (Accepted r _)).
    apply (stable_expression (SkipE (Val r.(output)))). intros fs extra. apply SkipES.
Defined.

(* Caesium evaluates an assignment's source before its destination.
   Return consumes the frame's allocation list, including local slots. *)
Definition next_stmt (run : expr_runner) (body : stmt_runner) : stmt_runner.
Proof.
  intros rf s σ slots.
  destruct s as [label|e|ot join e yes no| |o ot dst src k| |k| |e k];
    [ | | |exact Rejected| |exact Rejected| |exact Rejected|].
  - destruct (rf.(rf_fn).(f_code) !! label) as [next|] eqn:H; last exact Rejected.
    refine (resume _ (body rf next σ slots)). apply stable_statement. intros fs extra. by apply GotoS.
  - destruct (run e σ slots) as [r Hr|]; last exact Rejected.
    exact (resume (stable_inside (StmtCtx ReturnCtx rf) _ _ _ _ Hr)
      (check_exit rf r.(output) r.(final) r.(unused))).
  - destruct (run e σ slots) as [r Hr|]; last exact Rejected.
    destruct (branch ot r.(output) r.(final).(st_heap)) as [b Hb|]; last exact Rejected.
    refine (resume (stable_inside (StmtCtx (IfSCtx ot join yes no) rf) _ _ _ _ Hr)
      (resume _ (body rf (if b then yes else no) r.(final) r.(unused)))).
    apply (stable_statement (IfS ot join (Val r.(output)) yes no) rf). intros fs extra.
    exact (IfSS _ _ _ _ _ _ (with_caller (table_state r.(final) fs) extra) b (Hb extra)).
  - destruct o; [exact Rejected| |exact Rejected].
    destruct (run src σ slots) as [v Hv|]; last exact Rejected.
    destruct (run dst v.(final) v.(unused)) as [l Hl|]; last exact Rejected.
    destruct (write_value rf ot l.(output) v.(output) k l.(final)) as [τ Hτ|];
      last exact Rejected.
    exact (resume (stable_inside (StmtCtx (AssignRCtx Na1Ord ot dst k) rf) _ _ _ _ Hv)
      (resume (stable_inside (StmtCtx (AssignLCtx Na1Ord ot v.(output) k) rf) _ _ _ _ Hl)
      (resume Hτ (body rf k τ l.(unused))))).
  - refine (resume _ (body rf k σ slots)). apply stable_statement. intros fs extra. apply SkipSS.
  - destruct (run e σ slots) as [r Hr|]; last exact Rejected.
    refine (resume (stable_inside (StmtCtx (ExprSCtx k) rf) _ _ _ _ Hr)
      (resume _ (body rf k r.(final) r.(unused)))).
    apply (stable_statement (ExprS (Val r.(output)) k) rf). intros fs extra. apply ExprSS.
Defined.

(* Fuel bounds the depth of this search. A run out of fuel or a failed
   check never proves that a program is stuck or that it diverges. *)
Fixpoint runners (fuel : nat) : expr_runner * stmt_runner :=
  match fuel with
  | 0%nat => ((λ _ _ _, Rejected), (λ _ _ _ _, Rejected))
  | S n => let '(run, body) := runners n in (next_expr run body, next_stmt run body)
  end.

Definition execute fuel slots e σ := (runners fuel).1 e σ slots.

Theorem execution_path fuel slots e σ :
  succeeded (execute fuel slots e σ) = true -> ∃ v τ, native_path (to_rtexpr e) σ v τ.
Proof. apply witness_path. Qed.
