From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CodeNames Interop.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionExact
  ExpressionEffects ExpressionSequence ExpressionFrame Block FlowPath HeldCalls.

(* Specialize a caller after binding its arguments. Only effect-free
   references can be captured here. Resolution of the callable object
   itself is still performed by the runtime at each invocation. *)
Module CallPlan.
  Definition plan (Id : Type) := (Id * list (Held.request Id))%type.

  (* A summary can identify a successful result by an argument
     position. Missing evidence or a bad position leaves it unknown.
     Nothing here predicts success or constrains a failure. *)
  Definition forecast (Id : Type) := Id -> list Id -> option nat.
  Definition none {Id} : forecast Id := λ _ _, None.
  Definition learned {Id} (rule : forecast Id) (req : Held.request Id) :=
    rule req.1 req.2 ≫= λ i, req.2 !! i.

  Definition faithful {Id W} (rule : forecast Id) (invoke : positional W Id Id)
      (valid : W -> Prop) :=
    ∀ f xs w v t, valid w -> invoke f xs w (Returned v) t ->
      valid t ∧ ∀ y, learned rule (f,xs) = Some y -> y = v.

  Lemma none_faithful {Id W} (invoke : positional W Id Id) :
    faithful none invoke (λ _,True).
  Proof. intros f xs w v t _ _. split; first done. by intros y. Qed.

  Section Check.
    Context `{EqDecision Name} {Id : Type}.
    Implicit Types (env : Name -> option Id) (table : pools Id)
      (locals : list (Name * datum Id)).

    Definition known locals (name : Name) :=
      match fetch name locals with Some (ObjectValue x) => Some x | _ => None end.
    Definition update env (name : Name) (guess : option Id) (y : Name) :=
      match decide (y = name) with left _ => guess | right _ => env y end.
    Definition mask env name := update env name None.
    Definition capture table env (e : Expr.expression Name) :=
      match e with
      | Expr.Local name => env name
      | Expr.Constant i => constants table !! i
      | Expr.NameLiteral i => name_ids (name_literals table) !! i
      | _ => None
      end.
    Fixpoint vector table env args :=
      match args with
      | [] => Some []
      | e::rest => capture table env e ≫= λ x, cons x <$> vector table env rest
      end.
    Definition invocation table env e : option (Held.request Id) :=
      match e with
      | Expr.Call fn args => capture table env fn ≫= λ f,
          pair f <$> vector table env args
      | _ => None
      end.
    Fixpoint scan (rule : forecast Id) table env (bs : bindings Name) stmt : option (plan Id) :=
      match bs with
      | [] => let 'Expr.Return e := stmt in (λ x, (x,[])) <$> capture table env e
      | (name,rhs)::more => invocation table env rhs ≫= λ req,
          (λ p, (p.1,req::p.2)) <$>
            scan rule table (update env name (learned rule req)) more stmt
      end.
    Definition gather := scan none.
    Definition prepare (rule : forecast Id) (b : local_block Name Id) xs :=
      let body := returning b in
      if bool_decide (NoDup (formals body) ∧ length xs = length (formals body))
      then scan rule (body_pool body) (known (body_locals body xs)) (initializers b)
          (body_statement body)
      else None.
    Definition lower := prepare none.

    Definition agrees env locals :=
      ∀ name x, env name = Some x -> fetch name locals = Some (ObjectValue x).
    Lemma known_agrees locals : agrees (known locals) locals.
    Proof.
      intros name x. unfold known. destruct (fetch name locals) as [[y|z]|]; naive_solver.
    Qed.
    Lemma after_result env locals name guess v :
      agrees env locals -> (∀ y, guess = Some y -> y = v) ->
      agrees (update env name guess) ((name,ObjectValue v)::locals).
    Proof.
      intros Henv Hguess y x. unfold update. cbn [fetch]. case_decide; last by apply Henv.
      intros Hx. by rewrite (Hguess _ Hx).
    Qed.

    Lemma masked env locals name v :
      agrees env locals -> agrees (mask env name) ((name,ObjectValue v)::locals).
    Proof. intros H. apply after_result; first done. by intros y. Qed.

    Context {W : Type}.
    Variable api : expression_runtime W Id.
    Variable table : pools Id.
    Variable env : Name -> option Id.
    Variable locals : list (Name * datum Id).
    Hypothesis Henv : agrees env locals.

    Lemma capture_at e w x :
      capture table env e = Some x ->
      expression_at api table locals e w (Returned (ObjectValue x)) w.
    Proof.
      destruct e; try discriminate.
      - intros H. apply exact_local. by apply Henv.
      - apply exact_constant.
      - cbn [capture]. intros H mode k fail. cbn [evaluate]. by rewrite H observe_success.
    Qed.

    Lemma vector_at args w xs :
      vector table env args = Some xs ->
      arguments_at api table locals args w (Returned xs) w.
    Proof.
      induction args as [|e rest IH] in xs |- *; first by intros [= <-].
      cbn [vector]. intros (x & Hx & Htail)%bind_Some.
      apply fmap_Some in Htail as (ys & Hys & ->).
      eapply exact_cons; [exact (capture_at _ _ _ Hx)|by apply IH].
    Qed.

    Lemma invocation_at e mode w f xs :
      invocation table env e = Some (f,xs) ->
      expression_path api table mode locals e w (call_object api f xs) w.
    Proof.
      destruct e; try discriminate. cbn [invocation].
      intros (x & Hx & Hargs)%bind_Some.
      apply fmap_Some in Hargs as (ys & Hys & [= -> ->]).
      eapply invoke_path; [exact (capture_at _ _ _ Hx)|by apply vector_at].
    Qed.
  End Check.

  Section Observe.
    Context {W Id : Type}.
    Variable invoke : positional W Id Id.
    Variable x : Id.
    Variable mode : observation.

    Fixpoint observe (calls : list (Held.request Id)) saved w
        (post : Held.answer Id Id -> W -> Prop) :=
      match calls with
      | [] => post (saved,Returned x) w
      | (f,xs)::more => observe_effect mode (invoke f xs) w
          (λ y u, observe more (y::saved) u post)
          (λ err, post (saved,Raised err))
      end.
  End Observe.

  Section Sound.
    Context `{EqDecision Name} {W Id : Type}.
    Variable api : expression_runtime W Id.
    Variable mode : observation.
    Variable post : expression_result Id -> W -> Prop.
    Local Notation exit := (λ out : Held.answer Id Id, post (tagged_exit ObjectValue out.2)).

    Section WithRules.
      Variable rule : forecast Id.
      Variable valid : W -> Prop.
      Hypothesis Hrule : faithful rule (call_object api) valid.

      Theorem scan_checked table bs stmt env locals x calls saved w :
        valid w -> agrees env locals ->
        scan rule table env (bs : bindings Name) stmt = Some (x,calls) ->
        evaluate_bindings api table mode stmt bs locals w post <->
          observe (call_object api) x mode calls saved w exit.
      Proof.
        induction bs as [|[name e] bs IH] in env,locals,calls,saved,w |- *; intros Hw Henv.
        - destruct stmt as [e]. cbn [scan]. intros (y & Hread & [= -> ->])%fmap_Some.
          cbn [evaluate_bindings evaluate_return].
          by rewrite (capture_at api table env locals Henv _ w _ Hread).
        - cbn [scan]. intros ([f xs] & Hcall & Htail)%bind_Some.
          apply fmap_Some in Htail as ([y rest] & Hrest & [= -> ->]).
          cbn [evaluate_bindings observe fst snd].
          rewrite (invocation_at api table env locals Henv _ mode w _ _ Hcall).
          apply observe_reachable. intros v u Hv.
          destruct (Hrule _ _ _ _ _ Hw Hv) as [Hu Hresult].
          eapply IH; [done| |exact Hrest]. by apply after_result.
      Qed.

      Theorem specialized (b : local_block Name Id) xs x calls w :
        valid w -> prepare rule b xs = Some (x,calls) ->
        evaluate_block api mode b xs w post <->
          observe (call_object api) x mode calls [] w exit.
      Proof.
        intros Hw. unfold prepare. case_bool_decide; last done. intros Hplan.
        unfold evaluate_block. eapply scan_checked; [done| |exact Hplan]. by apply known_agrees.
      Qed.
    End WithRules.

    Theorem gather_checked table bs stmt env locals x calls saved w :
      agrees env locals ->
      gather table env (bs : bindings Name) stmt = Some (x,calls) ->
      evaluate_bindings api table mode stmt bs locals w post <->
        observe (call_object api) x mode calls saved w exit.
    Proof. exact (scan_checked _ _ (none_faithful _) _ _ _ _ _ _ _ _ _ I). Qed.

    Theorem lower_checked (b : local_block Name Id) xs x calls w :
      lower b xs = Some (x,calls) ->
      evaluate_block api mode b xs w post <->
        observe (call_object api) x mode calls [] w exit.
    Proof. exact (specialized _ _ (none_faithful _) _ _ _ _ _ I). Qed.
  End Sound.
End CallPlan.
