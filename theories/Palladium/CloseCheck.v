From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  OperandSort Block BlockCheck CloseArgument CloseArguments.

Lemma check_capture i scope program :
  i < constant_slots scope ->
  check_segments scope (SaveCode [LoadConstant i] program) =
  check_segments (save_sort scope RefSort) program.
Proof.
  intros Hi. apply Nat.ltb_lt in Hi.
  cbn [check_segments check_result inspect_code inspect_op]. unfold check_result.
  cbn [inspect_code inspect_op]. unfold inspect_op. rewrite bool_decide_true //.
  by rewrite /produces Hi.
Qed.

Section Sorts.
  Context `{EqDecision Name} {Id : Type}.
  Implicit Types b closed : local_block Name Id.

  Lemma close_analyze_one b i v closed argc :
    closes b i v closed ->
    analyze_block closed argc =
      (λ pair, (pair.1, SaveCode [LoadConstant i] pair.2)) <$> analyze_block b (S argc).
  Proof.
    intros Hc. destruct (close_pool _ _ _ _ Hc) as [Hpool [_ Hi]].
    unfold analyze_block. rewrite Hpool (close_emit _ _ _ _ _ Hc).
    destruct (emit_block b (S argc)) as [program|]; last done.
    cbn [mbind option_bind fmap option_fmap option_map].
    rewrite check_capture; last by apply lookup_lt_Some in Hi.
    rewrite /save_sort. cbn [input_sorts constant_slots name_slots replicate].
    by destruct (check_segments _ program).
  Qed.

  (* Even rejection is preserved, for example when the returned
     expression uses a captured object where a scalar is required. *)
  Theorem closed_analysis b slots captured closed argc :
    close_arguments b slots = Some (captured,closed) ->
    analyze_block closed argc =
      (λ pair, (pair.1,close_program slots pair.2)) <$>
        analyze_block b (length captured + argc).
  Proof.
    induction slots as [|i slots IH] in b,captured |- *.
    - intros [= <- <-]. cbn [length Nat.add close_program].
      by destruct (analyze_block b argc) as [[s code]|].
    - intros Hc. apply close_more in Hc as (x & mid & vs & Hx & Hrest & ->).
      rewrite (IH _ _ Hrest) (close_analyze_one _ _ _ _ _ Hx).
      cbn [length Nat.add]. by destruct (analyze_block b (S (length vs + argc))).
  Qed.

  Corollary closed_object b slots captured closed argc :
    close_arguments b slots = Some (captured,closed) ->
    object_block closed argc =
      close_program slots <$> object_block b (length captured + argc).
  Proof.
    intros Hc. unfold object_block. rewrite (closed_analysis _ _ _ _ _ Hc).
    by destruct (analyze_block b _) as [[[|] code]|].
  Qed.
End Sorts.
