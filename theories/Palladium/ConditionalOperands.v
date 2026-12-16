From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Length Condition.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionEffects
  ExpressionSequence Conditional.

Definition selected_local {Name} take (a b : Name) :=
  Conditional.Guard take (Conditional.Strict (Expr.Local a)) (Conditional.Strict (Expr.Local b)).
Definition guarded_length {Name} (a : Name) :=
  let x := Conditional.Strict (Expr.Local a) in
  Conditional.IfElse x (Conditional.RawLength x) (Conditional.Strict (Expr.Scalar 0)).

Section Operands.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable truth : Id -> effect W bool Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Local Notation run mode := (return_term api truth table locals mode).

  (* Already evaluated objects recover exactly the shared operand
     relation. More generally the second expression can have effects. *)
  Lemma local_operand take a b x y mode w post :
    fetch a locals = Some (ObjectValue x) ->
    fetch b locals = Some (ObjectValue y) ->
    (run mode (selected_local take a b) w post <->
      observe_effect mode (operand truth take x y) w
        (λ value, post (Returned (ObjectValue value))) (λ e, post (Raised e))).
  Proof.
    intros Ha Hb. unfold return_term, selected_local.
    cbn [evaluate_term evaluate]. unfold followed. rewrite Ha Hb /= observe_success.
    rewrite /operand observe_chain.
    - apply observe_continues. intros flag u. rewrite observe_success /pick.
      destruct (Bool.eqb take flag); last done. by rewrite observe_success.
    - intros _ flag u _. by exists (Returned (pick take x y flag)),u.
  Qed.

  (* The truth callback can change the object or its class. The second
     measurement therefore runs in the world reached by a *true* test.
     A required observation includes progress there, even if a different
     outcome of the test already suffices for a completed runtime call. *)
  Lemma local_guarded_length a x mode w post :
    fetch a locals = Some (ObjectValue x) ->
    (mode = Required -> ∀ u, truth x w (Returned true) u ->
      ∃ r t, raw_length api x u r t) ->
    (run mode (guarded_length a) w post <->
      observe_effect mode (guarded truth (raw_length api) x) w
        (λ n, post (Returned (ScalarValue n))) (λ e, post (Raised e))).
  Proof.
    intros Ha Hready. unfold return_term, guarded_length.
    cbn [evaluate_term evaluate]. unfold followed. rewrite Ha /= observe_success.
    rewrite /guarded observe_chain.
    - apply observe_continues. intros [] u.
      + rewrite observe_success /= observe_lift /read_count observe_chain.
        * apply observe_continues. intros n t. by rewrite observe_success.
        * intros _ n t _. by exists (Returned (length_Z n)),t.
      + by rewrite !observe_success.
    - intros Hr [] u H.
      + destruct (Hready Hr u H) as (r & t & Hsize).
        exists (integer r),t. apply read_count_exact. by exists r.
      + by exists (Returned 0%Z),u.
  Qed.
End Operands.
