From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame
  ExpressionEffects ExpressionObservations Block StatementSlots Statements StatementCheck
  StatementRaise StatementAssign CatchDecision NestedCatch NestedCatchRuns StoredLocals.

(* The suite checker can specialize a straight-line block whose bound
   and final results are objects. Expressions themselves may compute
   with scalars. Each assignment commits after the entire RHS. *)
Fixpoint store_bindings `{EqDecision Name} (omit names : list Name)
    (bs : bindings Name) (stmt : Expr.statement Name) : Suite.source Name :=
  match bs with
  | [] => Suite.Leaf (Stmt.End stmt)
  | (name,rhs)::rest =>
      let target := slot_for omit names name in
      Suite.Evaluate rhs target (store_bindings omit (LocalStore.after_names target names) rest stmt)
  end.

Definition store_block `{EqDecision Name} {Id} (omit : list Name) (b : local_block Name Id) :=
  store_bindings omit (formals (returning b)) (initializers b) (body_statement (returning b)).

Lemma leave_value {Id A E} place (out : local_result Id A E) :
  (LocalStore.leave place out).2 = out.2.
Proof. by destruct place as [|[|]]. Qed.

Section Run.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable stmt : Expr.statement Name.
  Variable omit : list Name.
  Local Notation scope names xs := (zip names (body_inputs xs)).
  Local Notation place name names := (LocalStore.locate (slot_for omit names name) names).
  Local Notation extend name names := (LocalStore.after_names (slot_for omit names name) names).

  Lemma binding_step mode name rhs bs env names xs w post code :
    same_locals env names xs -> object_code table names (Expr.Return rhs) = Some code ->
    (evaluate_bindings api table mode stmt ((name,rhs)::bs) env w post <->
      evaluate_return api table (scope names xs) mode (Expr.Return rhs) w
       (λ r t, match r with
               | Returned v => evaluate_bindings api table mode stmt bs ((name,v)::env) t post
               | Raised e => post (Raised e) t
               end)).
  Proof. intros Henv Hcode. symmetry. rewrite -(same_return _ _ _ _ _ _ Henv _ _ _ _ Hcode). done. Qed.

  Definition expression_ready (names : list Name) (xs : list Id) expr w :=
    evaluate_return api table (scope names xs) Required expr w (λ _ _,True).

  (* The next operation must make progress for every possible successful
     value and world. A failure transfers control directly to the caller. *)
  Fixpoint stores_ready names (bs : bindings Name) xs w :=
    match bs with
    | [] => expression_ready names xs stmt w
    | (name,rhs)::rest =>
        expression_ready names xs (Expr.Return rhs) w ∧
        ∀ v t, statement_expression api table names (Expr.Return rhs) xs w (Returned v) t ->
          stores_ready (extend name names) rest (LocalStore.values (place name names) v xs) t
    end.
End Run.

Section Correspondence.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable stmt : Expr.statement Name.
  Variable omit : list Name.
  Local Notation runtime := (api s).
  Local Notation lexical := (evaluate_bindings runtime table).
  Local Notation action names bs :=
    (suite_effect api model table missing policy s names (store_bindings omit names bs stmt)).
  Local Notation valid names bs := (check_suite table names (store_bindings omit names bs stmt)).
  Local Notation mask := (tagged_exit (Id:=Id) ObjectValue).
  Local Notation place name names := (LocalStore.locate (slot_for omit names name) names).
  Variable post : expression_result Id -> W -> Prop.

  Lemma stored_possible names bs env xs code w :
    same_locals env names xs -> valid names bs = Some code ->
    (lexical Possible stmt bs env w post <->
      ∃ out t, action names bs xs w out t ∧ post (mask out.2) t).
  Proof.
    induction bs as [|[name rhs] bs IH] in names,env,xs,w,code |- *; intros Henv Hcheck.
    - apply fmap_Some in Hcheck as (ops & Hops & _).
      apply fmap_Some in Hops as (result & Hresult & _).
      cbn [evaluate_bindings]. rewrite (same_return _ _ _ _ _ _ Henv _ _ _ _ Hresult)
        (checked_possible _ _ _ _ _ _ (proj1 Henv) Hresult). split.
      + intros (r & t & Hr & Hpost). by exists (xs,r),t.
      + intros (out & t & [_ Hr] & Hpost). by exists out.2,t.
    - apply checked_eval in Hcheck as (ops & tail & _ & Hrhs & Htail).
      rewrite (binding_step _ _ _ _ _ _ _ _ _ _ _ _ _ Henv Hrhs)
        (checked_possible _ _ _ _ _ _ (proj1 Henv) Hrhs). split.
      + intros ([v|e] & mid & Hr & Hnext).
        * apply (IH _ _ _ tail mid (after_slot omit _ _ _ name v Henv) Htail)
            in Hnext as (out & t & Hrun & Hpost).
          exists (LocalStore.leave (place name names) out),t. split; last by rewrite leave_value.
          exists (Returned v),mid. split; first done. by exists out.
        * exists (xs,Raised e),mid. split; last done. by exists (Raised e),mid.
      + intros (out & t & ([v|e] & mid & Hr & Hnext) & Hpost).
        * destruct Hnext as (current & Hrun & ->). rewrite leave_value in Hpost.
          exists (Returned v),mid. split; first done.
          apply (IH _ _ _ tail mid (after_slot omit _ _ _ name v Henv) Htail).
          by exists current,t.
        * destruct Hnext as [-> ->]. by exists (Raised e),mid.
  Qed.

  Lemma stored_required names bs env xs code w :
    same_locals env names xs -> valid names bs = Some code ->
    (lexical Required stmt bs env w post <->
      stores_ready runtime table stmt omit names bs xs w ∧
      ∀ out t, action names bs xs w out t -> post (mask out.2) t).
  Proof.
    induction bs as [|[name rhs] bs IH] in names,env,xs,w,code |- *; intros Henv Hcheck.
    - apply fmap_Some in Hcheck as (ops & Hops & _).
      apply fmap_Some in Hops as (result & Hresult & _).
      cbn [evaluate_bindings]. rewrite (same_return _ _ _ _ _ _ Henv _ _ _ _ Hresult)
        (checked_required _ _ _ _ _ _ (proj1 Henv) Hresult).
      split; intros [Hready Hall]; split; try exact Hready.
      + intros out t [_ Hr]. by apply Hall.
      + intros r t Hr. by apply (Hall (xs,r)).
    - apply checked_eval in Hcheck as (ops & tail & _ & Hrhs & Htail).
      rewrite (binding_step _ _ _ _ _ _ _ _ _ _ _ _ _ Henv Hrhs)
        (checked_required _ _ _ _ _ _ (proj1 Henv) Hrhs).
      have Hrest v mid := IH _ _ _ tail mid (after_slot omit _ _ _ name v Henv) Htail.
      split.
      + intros [Hready Hall]. split.
        * split; first exact Hready. intros v t Hr.
          exact (proj1 (proj1 (Hrest v t) (Hall (Returned v) t Hr))).
        * intros out t ([v|e] & mid & Hr & Hstep).
          -- destruct Hstep as (current & Hrun & ->). rewrite leave_value.
             exact (proj2 (proj1 (Hrest v mid) (Hall (Returned v) mid Hr)) current t Hrun).
          -- destruct Hstep as [-> ->]. exact (Hall (Raised e) mid Hr).
      + intros [[Hready Hnext] Hall]. split; first exact Hready.
        intros [v|e] mid Hr.
        * apply (proj2 (Hrest v mid)). split; first by apply Hnext.
          intros current t Hrun. rewrite -(leave_value (place name names)).
          apply Hall. exists (Returned v),mid. split; first done. by exists current.
        * apply (Hall (xs,Raised e) mid). by exists (Raised e),mid.
  Qed.
End Correspondence.
