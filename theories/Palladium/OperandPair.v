From Stdlib Require Import String ssreflect.
From stdpp Require Import list sets.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame ExpressionEffects
  ExpressionSequence Flow FlowRuns FlowPath FlowReturn StatementCheck Statements Block
  GetterProgram OperandProgram OperandPreview OperandLayout.

Local Open Scope nat_scope.

Definition twice_effect {V} (sample : effect V nat nat) :=
  chain sample (λ _, chain sample (λ _, succeed 2)).

(* A host can run each complete RHS on its own shared stack.
   Retain all public and private changes across the two invocations.
   The second one is skipped when the first raises. *)
Section Execution.
  Context {V : Type}.
  Variable api : expression_runtime V nat.
  Variable abort : bool.
  Variable sample : effect V nat nat.
  Local Notation xs := (sample_args abort).
  Local Notation locals := (zip twice_names (body_inputs xs)).
  Local Notation result := (tagged_exit (Id:=nat) ObjectValue).
  Hypothesis Hrun : ∀ w r t, sample w r t <->
    flow_execution sample_source api no_bits xs w r t.

  Local Lemma checked_rhs :
    object_code sample_pool twice_names (Expr.Return outer_call) = Some sample_surface.
  Proof. by vm_compute. Qed.

  Local Lemma distinct : NoDup twice_names.
  Proof. unfold twice_names. by repeat constructor; set_solver. Qed.

  Lemma observed_sample w :
    expression_path api sample_pool Possible locals outer_call w sample w.
  Proof.
    apply (return_as_call api no_bits 9 sample_pool twice_names outer_call xs
      sample_surface distinct eq_refl checked_rhs). apply Hrun.
  Qed.

  Lemma action_sample w r t :
    sample w r t <-> statement_expression api sample_pool twice_names
      (Expr.Return outer_call) xs w r t.
  Proof.
    rewrite Hrun. apply (single_return api no_bits 9 sample_pool twice_names outer_call xs
      sample_surface distinct eq_refl checked_rhs).
  Qed.

  Theorem twice_execution w post :
    evaluate_block api Possible twice xs w post <->
    ∃ r t, twice_effect sample w r t ∧ post (result r) t.
  Proof.
    eapply iff_trans with (B:=observe_effect Possible (twice_effect sample) w
      (λ x, post (Returned (ObjectValue x))) (λ e, post (Raised e))); last first.
    { split; intros (r & t & H & Hpost); exists r,t; split; try done; by destruct r. }
    let evaluate_one := constr:(evaluate api sample_pool locals Possible outer_call) in
    let yes := constr:(λ x, post (Returned (ObjectValue x))) in
    let no := constr:(λ e, post (Raised e)) in
    change (evaluate_one w
      (λ _ u, evaluate_one u (λ _ z, observe_effect Possible (succeed (ObjectValue 2)) z (λ v, post (Returned v)) no) no) no <->
      observe_effect Possible (twice_effect sample) w yes no).
    rewrite observed_sample /twice_effect observe_chain; last done.
    apply observe_reachable. intros x u _.
    rewrite observed_sample observe_chain; last done. apply observe_reachable.
    intros y t _. by rewrite !observe_success.
  Qed.
End Execution.
