From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionFrame OperandSort SortProgress SegmentEffect Block BlockCompiler BlockCheck.

Section Progress.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Local Notation scope inputs := (runtime_layout table inputs).
  Local Notation action := (segment_effect api table).
  Local Notation possible := (run_segments api table Possible).

  Lemma segment_sort inputs code w r t s :
    check_result (scope inputs) code = Some s ->
    action inputs code w r t -> result_has_sort s r.
  Proof.
    intros Hs (n & Hrun). apply check_result_iff in Hs.
    exact (sorted_prefix api table inputs s (Evaluating [] code) _ _ _ _ Hs Hrun).
  Qed.

  (* The suffix has the representation checked for this prefix.
     A caller can attach independent facts about these same values,
     such as the exact callee or the payload of a name. *)
  Lemma checked_tail inputs code rest w s v after :
    check_segments (scope inputs) (SaveCode code rest) = Some s ->
    action inputs code w (Returned v) after ->
    check_segments (scope (v :: inputs)) rest = Some s.
  Proof.
    cbn [check_segments]. intros H Hrun. apply bind_Some in H as (k & Hk & Hrest).
    change (check_segments (save_sort (scope inputs) (sort_of v)) rest = Some s).
    have Hv : sort_of v = k := segment_sort _ _ _ _ _ _ Hk Hrun. by rewrite Hv.
  Qed.

  Lemma segments_sort program inputs w s out after :
    check_segments (scope inputs) program = Some s ->
    possible program inputs w (λ r t, r = out ∧ t = after) ->
    result_has_sort s out.
  Proof.
    induction program as [code|code rest IH] in inputs,w |- *; cbn [run_segments].
    - intros H Hrun. apply segment_possible in Hrun as (r & t & Hr & -> & ->).
      exact (segment_sort _ _ _ _ _ _ H Hr).
    - intros H Hrun. apply segment_possible in Hrun as ([v|e] & t & Hr & Hnext).
      + eapply IH; last exact Hnext. exact (checked_tail _ _ _ _ _ _ _ H Hr).
      + by destruct Hnext as [<- _].
  Qed.
End Progress.

Theorem block_result_sort `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    (b : local_block Name Id) xs s program w out after :
  analyze_block b (length xs) = Some (s,program) ->
  evaluate_block api Possible b xs w (λ r t, r = out ∧ t = after) ->
  result_has_sort s out.
Proof.
  intros H. apply analyze_block_iff in H as [Hlower Hsort].
  rewrite (compile_block _ _ _ _ _ _ _ Hlower).
  exact (segments_sort _ _ _ _ _ _ _ _ Hsort).
Qed.
