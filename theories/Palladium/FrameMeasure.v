From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Integral Boxing.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEffects
  ExpressionMachine ExpressionOwnership ExpressionBoundary ExpressionTyping
  FrameExpression FrameOperations FrameBoxing.

Section Rules.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation policy := (private_roots extra).
  Local Notation checked := (open_expression api table locals γ heap policy).
  Local Notation operation := (open_operation table locals γ heap policy).
  Local Notation size := (raw_length api).
  Local Notation scalar := (length_value (scalar_bound api)).
  Local Notation tag := (λ n : scalar, ScalarValue (Id := Id) (length_Z n)).
  Implicit Types (stack : list (datum Id)) (w : W) (k : datum Id -> W -> Prop)
    (fail : Id -> W -> Prop).

  Hypothesis Hsize : scalar_contract γ heap extra api.

  (* A standalone instruction sequence can finish with a scalar.
     Its postcondition can use both the original bounded measure and
     the actual successor world, including on the error path. *)
  Lemma typed_raw_input inputs i x w post :
    inputs !! i = Some (ObjectValue x) ->
    (∀ r after, size x w r after -> post (tagged_exit tag r) after) ->
    expression_typed api table inputs γ heap policy post [] [ReadLocal i;MeasureLength] w.
  Proof.
    intros Hi Hpost. eapply type_local; first exact Hi. constructor.
    - apply (scalar_support γ heap extra api x (input_roots table inputs) w Hsize).
    - intros v after Hrun. apply lift_value_exact in Hrun as (r & Ha & Heq).
      constructor. rewrite Heq. by apply Hpost.
    - intros err after Hrun. apply lift_value_exact in Hrun as (r & Ha & Heq).
      rewrite Heq. by apply Hpost.
  Qed.

  Lemma open_raw_operand e stack w k fail :
    checked e stack w (λ v mid, ∃ x, v = ObjectValue x ∧
      (∀ n after, size x mid (Returned n) after -> k (tag n) after) ∧
      (∀ err after, size x mid (Raised err) after -> fail err after)) fail ->
    checked (Expr.RawLength e) stack w k fail.
  Proof.
    intros He. apply open_measure. eapply open_weaken; first exact He; last done.
    intros v mid (x & -> & Hs & He'). split.
    - apply (scalar_support γ heap extra api x (active_roots table locals.*2 stack) mid Hsize).
    - split.
      + intros u after Hrun. apply lift_value_exact in Hrun as ([n|err] & Hr & Htag); last done.
        injection Htag as ->. by apply Hs.
      + intros err after Hrun. apply lift_value_exact in Hrun as ([n|e'] & Hr & Htag); first done.
        injection Htag as ->. by apply He'.
  Qed.

  Variable ints : integral_model W Id Id.
  Hypothesis Hwrap : wrap_integer api = box_integer ints.
  Hypothesis Hmake : constructor_contract γ heap extra api ints.

  Lemma open_make_length (n : scalar) stack w k fail :
    (∀ y after, box_length ints n w (Returned y) after -> k (ObjectValue y) after) ->
    (∀ err after, box_length ints n w (Raised err) after -> fail err after) ->
    operation (wrap_effect api (tag n)) (tag n :: stack) w k fail.
  Proof.
    intros Hs He. split.
    - by apply (constructor_support γ heap extra api ints n).
    - rewrite /wrap_effect Hwrap. split.
      + intros v after Hrun. apply lift_value_exact in Hrun as ([y|err] & Hr & Htag); last done.
        injection Htag as ->. by apply Hs.
      + intros err after Hrun. apply lift_value_exact in Hrun as ([y|e'] & Hr & Htag); first done.
        injection Htag as ->. by apply He.
  Qed.

  (* The argument can itself call other participants. Use the world
     after its evaluation, then run size and construction in sequence.
     Either failure transfers its pending root exactly once. *)
  Lemma open_boxed_length e stack w k fail :
    checked e stack w (λ v mid, ∃ x, v = ObjectValue x ∧
      (∀ y after, boxed_size ints size x mid (Returned y) after -> k (ObjectValue y) after) ∧
      (∀ err after, boxed_size ints size x mid (Raised err) after -> fail err after)) fail ->
    checked (Expr.BoxInteger (Expr.RawLength e)) stack w k fail.
  Proof.
    intros He. apply open_box, open_raw_operand. eapply open_weaken; first exact He; last done.
    intros v mid (x & -> & Hvalue & Herror). exists x. split; first done. split.
    - intros n next Hn. apply open_make_length.
      + intros y after Hmake'. apply Hvalue. by exists (Returned n), next.
      + intros err after Hmake'. apply Herror. by exists (Returned n), next.
    - intros err after Herr. apply Herror. by exists (Raised err), after.
  Qed.
End Rules.
