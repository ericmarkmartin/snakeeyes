From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame
  OperandSort SortProgress SortCheck SegmentEffect Block BlockCheck BlockProgress Flow FlowCompiler.

(* Check both arms, even though only one executes. The test can
   produce a scalar or a reference. A proof that an actual returned
   reference denotes a Boolean is a separate semantic obligation. *)
Fixpoint check_routes scope path :=
  match path with
  | ExitRoute c => check_result scope c
  | BindRoute c next =>
      check_result scope c ≫= λ s, check_routes (save_sort scope s) next
  | TestRoute c yes no =>
      check_result scope c ≫= λ _,
      check_routes scope yes ≫= λ s,
      if bool_decide (check_routes scope no = Some s) then Some s else None
  end.

Lemma check_both scope c yes no s :
  check_routes scope (TestRoute c yes no) = Some s <->
  is_Some (check_result scope c) ∧
  check_routes scope yes = Some s ∧ check_routes scope no = Some s.
Proof.
  cbn [check_routes]. rewrite bind_Some. split.
  - intros (k & Hk & Hrest). apply bind_Some in Hrest as (t & Ht & Htest).
    case_bool_decide; last done. injection Htest as ->. split; first by exists k. done.
  - intros ([k Hk] & Hy & Hn). exists k. split; first done.
    apply bind_Some. exists s. split; first done. by case_bool_decide.
Qed.

Section Analysis.
  Context `{EqDecision Name} {Id : Type}.
  Variable b : Flow.routine Name Id.
  Local Notation table := (Flow.table b).

  Definition analyze_flow argc :=
    let layout := SortLayout (replicate argc RefSort)
      (length (constants table)) (length (name_literals table)) in
    emit_routine b argc ≫= λ p, (λ s, (s,p)) <$> check_routes layout p.

  Definition object_flow argc :=
    match analyze_flow argc with Some (RefSort,p) => Some p | _ => None end.

  Lemma analyze_flow_iff xs s path :
    analyze_flow (length xs) = Some (s,path) <->
      lower_routine b xs = Some path ∧
      check_routes (runtime_layout table (body_inputs xs)) path = Some s.
  Proof.
    rewrite /analyze_flow /lower_routine /runtime_layout body_input_sorts bind_Some. split.
    - intros (p & Hp & H). apply fmap_Some in H as (t & Ht & [= <- <-]). done.
    - intros [Hlower Hcheck]. exists path. split; first done. by rewrite Hcheck.
  Qed.

  Lemma object_flow_iff xs path :
    object_flow (length xs) = Some path <->
      lower_routine b xs = Some path ∧
      check_routes (runtime_layout table (body_inputs xs)) path = Some RefSort.
  Proof.
    rewrite -analyze_flow_iff /object_flow. destruct (analyze_flow _) as [[[|] p]|]; naive_solver.
  Qed.
End Analysis.

Lemma check_straight scope program :
  check_routes scope (straight_line program) = check_segments scope program.
Proof.
  induction program as [c|c next IH] in scope |- *; first done.
  cbn [straight_line check_routes check_segments].
  destruct (check_result scope c) as [s|]; [apply IH|done].
Qed.

Theorem object_straight `{EqDecision Name} {Id} (b : local_block Name Id) (xs : list Id) :
  object_flow (Flow.from_block b) (length xs) =
    straight_line <$> object_block b (length xs).
Proof.
  apply option_eq. intros p. rewrite object_flow_iff lower_straight !fmap_Some.
  split.
  - intros [(q & Hq & ->) Hcheck]. exists q. split; last done.
    apply object_block_iff. rewrite check_straight in Hcheck. done.
  - intros (q & Hq & ->). apply object_block_iff in Hq as [Hlower Hchecked].
    split; first by exists q. by rewrite check_straight.
Qed.

Section Progress.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable table : pools Id.
  Local Notation scope inputs := (runtime_layout table inputs).
  Local Notation possible := (run_routes api boolean table Possible).

  Lemma routes_sort path inputs w s out after :
    check_routes (scope inputs) path = Some s ->
    possible path inputs w (λ r t, r = out ∧ t = after) ->
    result_has_sort s out.
  Proof.
    induction path as [c|c next IH|c yes IHy no IHn] in inputs,w |- *; cbn [run_routes].
    - intros H (r & t & Hr & -> & ->)%segment_possible. by eapply segment_sort.
    - intros H ([v|e] & t & Hr & Hnext)%segment_possible.
      + apply bind_Some in H as (k & Hk & Hchecked).
        have Hv : sort_of v = k := segment_sort _ _ _ _ _ _ _ _ Hk Hr.
        apply (IH (v :: inputs) t); last done. by rewrite -Hv in Hchecked.
      + by destruct Hnext as [<- _].
    - intros (_ & Hy & Hn)%check_both ([v|e] & t & Hr & Hnext)%segment_possible.
      + destruct (branch_bit boolean v) as [[|]|]; [by eapply IHy|by eapply IHn|done].
      + by destruct Hnext as [<- _].
  Qed.
End Progress.
