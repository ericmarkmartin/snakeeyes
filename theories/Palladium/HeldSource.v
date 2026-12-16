From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallExecution
  NativeExamples NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFrame Block BlockCheck BlockRuns StackProgram FlowPath HeldCalls HeldSample HeldLower
  HeldObservation HeldOrigins HeldShape HeldFrame GetterHeap GetterProgram
  OperandProgram OperandOutcome.

Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* def many(run, pick, obj, use, reject):
       saved   = run(pick, obj, use)
       saved_  = run(pick, obj, use)
       saved__ = run(pick, obj, reject)
       return obj

   A Boolean selects the final operand of each source call. The
   function held in run performs the effectful attribute reads. *)
Module Many.
  Definition args := [10;22;2;8;11].
  Definition table : pools nat := Pools [] [].
  Definition body := Body 26 ["run";"pick";"obj";"use";"reject"] table
    (Expr.Return (Expr.Local "obj")).
  Definition rhs (abort : bool) :=
    Expr.Call (Expr.Local "run") [Expr.Local "pick"; Expr.Local "obj";
      Expr.Local (if abort then "reject" else "use")].
  Fixpoint suffix i :=
    match i with O => "" | S j => String.append "_" (suffix j) end.
  Definition slot i := String.append "saved" (suffix i).
  Fixpoint lines i (choices : list bool) : bindings string :=
    match choices with
    | [] => []
    | b::more => (slot i,rhs b) :: lines (S i) more
    end.
  Definition source choices := Block (lines 0 choices) body.

  Local Definition available (env : string -> option nat) :=
    env "run" = Some 10 ∧ env "pick" = Some 22 ∧ env "obj" = Some 2 ∧
    env "use" = Some 8 ∧ env "reject" = Some 11.
  Local Lemma preserve env i :
    available env -> available (CallPlan.mask env (slot i)).
  Proof. done. Qed.
  Local Lemma requests choices env i :
    available env ->
    CallPlan.gather table env (lines i choices) (body_statement body) = Some (2,samples choices).
  Proof.
    induction choices as [|abort more IH] in env,i |- *; intros Henv.
    - destruct Henv as (_ & _ & H & _).
      cbn [lines CallPlan.gather CallPlan.scan body body_statement CallPlan.capture]. by rewrite H.
    - have Hreq : CallPlan.invocation table env (rhs abort) = Some (10,sample_args abort).
      { destruct Henv as (Hrun & Hp & Ho & Hu & Hr).
        destruct abort; cbn [rhs CallPlan.invocation CallPlan.capture CallPlan.vector];
          by rewrite Hrun Hp Ho ?Hu ?Hr. }
      cbn [lines CallPlan.gather CallPlan.scan]. rewrite Hreq. cbn [mbind option_bind].
      apply fmap_Some. exists (2,samples more). split; last done.
      exact (IH _ (S i) (preserve env i Henv)).
  Qed.

  Theorem checked choices : CallPlan.lower (source choices) args = Some (2,samples choices).
  Proof.
    apply (requests choices (CallPlan.known (body_locals body args)) 0). done.
  Qed.

  Lemma compiled choices : is_Some (object_block (source choices) (length args)).
  Proof. exact (plan_compiles _ _ _ (checked choices)). Qed.

  Lemma source_at choices w r t :
    let result := sample_locals choices [] w in
    block_execution (source choices) operand_effective args w r t <->
    r = result.1.2 ∧ t = result.2.
  Proof.
    intros result. unfold operand_effective.
    rewrite (plan_block _ _ _ _ _ _ _ _ _ (checked choices)).
    split.
    - intros (saved & Hr). apply samples_exact in Hr as [H ->]. by rewrite -H.
    - intros [-> ->]. exists result.1.1. apply samples_exact.
      unfold result. by destruct (sample_locals choices [] w) as [[? ?] ?].
  Qed.

  Lemma responds choices w : responsive operand_calls (samples choices) w.
  Proof.
    induction choices as [|b more IH] in w |- *; first done.
    split.
    - exists (sample_result b w),Replaced. by apply operand_sample.
    - intros. apply IH.
  Qed.

  Theorem observed mode choices w post :
    let result := sample_locals choices [] w in
    evaluate_block operand_effective mode (source choices) args w post <->
    post (tagged_exit ObjectValue result.1.2) result.2.
  Proof.
    intros result.
    have H : Held.execute operand_calls 2 (samples choices) [] w result.1 result.2
      by apply samples_exact.
    rewrite (CallPlan.lower_checked _ _ _ _ _ _ _ _ (checked choices)).
    destruct mode.
    - rewrite observe_possible. split.
      + intros (out & t & Hr & Hpost). by apply samples_exact in Hr as [-> ->].
      + intros Hpost. by exists result.1,result.2.
    - rewrite observe_required. split.
      + intros [_ Hpost]. by apply Hpost.
      + intros Hpost. split; first apply responds.
        intros out t Hr. by apply samples_exact in Hr as [-> ->].
  Qed.
End Many.

(* use = use(obj)
   saved = use(obj)
   return obj

   Masking is necessary. The initial use is Echo and returns obj.
   Resolving both sites from the initial environment would call Echo
   twice instead of calling the non-callable receiver on the second line. *)
Module Masked.
  Definition rhs := Expr.Call (Expr.Local "use") [Expr.Local "obj"].
  Definition body := Body 26 ["use";"obj"] Many.table (Expr.Return (Expr.Local "obj")).
  Definition source := Block [("use",rhs);("saved",rhs)] body.
  Definition args := [8;2].

  Lemma fallback :
    is_Some (object_block source (length args)) ∧ CallPlan.lower source args = None.
  Proof. split; last done. by eexists. Qed.

  Lemma invalid_call w : effect_at (operand_calls 2 [2]) w (Raised 7) w.
  Proof.
    intros r t. have H : operand_dispatch 2 [2] w = OtherEntry by done.
    rewrite /operand_calls (call_selected operand_semantics _ _ _ _ H).
    apply (native_external_run operand_dispatch operand_host (reject_call 7)).
  Qed.

  Lemma observed mode w post :
    evaluate_block operand_effective mode source args w post <-> post (Raised 7) w.
  Proof.
    pose (local := body_locals body args).
    pose (next := ("use",ObjectValue 2)::local).
    pose proof (CallPlan.invocation_at operand_effective Many.table _ local
      (CallPlan.known_agrees local) rhs mode w 8 [2] eq_refl) as Hfirst.
    pose proof (CallPlan.invocation_at operand_effective Many.table _ next
      (CallPlan.known_agrees next) rhs mode w 2 [2] eq_refl) as Hsecond.
    change (evaluate_bindings operand_effective Many.table mode (body_statement body)
      [("use",rhs);("saved",rhs)] local w post <-> post (Raised 7) w).
    cbn [evaluate_bindings]. rewrite Hfirst (observe_at _ _ _ _ _ _ _ (operand_echo 2 w)).
    cbn [dispatch_exit]. fold next.
    by rewrite Hsecond (observe_at _ _ _ _ _ _ _ (invalid_call w)).
  Qed.

  Lemma stale w :
    Held.execute operand_calls 2 [(8,[2]);(8,[2])] [] w ([2;2],Returned 2) w.
  Proof.
    exists (Returned 2),w. split; first by apply operand_echo.
    exists (Returned 2),w. split; first by apply operand_echo. done.
  Qed.
End Masked.

(* Checking only completed runs would miss the reachable third
   state. Its second call has no successor in this relation. *)
Module MissingSuffix.
  Definition action : positional nat nat nat :=
    λ _ _ w r t, r = Returned 2 ∧
      ((w = 0 ∧ (t = 1 ∨ t = 2)) ∨ (w = 1 ∧ t = 1)).
  Local Notation requests := (samples [false;false]).
  Local Notation run := (Held.execute action 2 requests [] 0).
  Local Notation returns := (λ out : Held.answer nat nat, λ t, out.2 = Returned 2 ∧ t = 1).

  Example one_execution : run ([2;2],Returned 2) 1.
  Proof.
    exists (Returned 2),1. split; first by split; [done|left; auto].
    exists (Returned 2),1. split; last done. by split; [done|right].
  Qed.

  Example all_completions out t : run out t -> returns out t.
  Proof.
    intros (r & u & (-> & Hfirst) & q & v & (-> & Hsecond) & -> & ->).
    cbn. naive_solver.
  Qed.

  Example blocked :
    ¬ CallPlan.observe action 2 Required requests [] 0 returns.
  Proof.
    rewrite observe_required. intros [[_ H] _].
    destruct (H 2 2 (ltac:(split; first done; left; auto))) as [(r & t & _ & Ht) _].
    naive_solver.
  Qed.
End MissingSuffix.
