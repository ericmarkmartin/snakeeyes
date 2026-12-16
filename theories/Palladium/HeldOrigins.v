From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import CodeNames.
From SnakeEyes.Palladium Require Import Named Expression ExpressionFrame
  Block StoredRelease HeldCalls HeldLower.

(* Each captured reference comes from an argument or a pool entry.
   Locals initialized by callbacks are deliberately outside this set
   even when a later proof might identify their returned value. *)
Section Origins.
  Context `{EqDecision Name} {Id : Type}.
  Implicit Types (table : pools Id) (env : Name -> option Id)
    (names : list Name) (xs : list Id) (n : Name) (x : Id).

  Lemma known_origin names xs n x :
    CallPlan.known (zip names (body_inputs xs)) n = Some x -> x ∈ xs.
  Proof.
    induction names as [|name names IH] in xs |- *; destruct xs as [|y ys]; try discriminate.
    unfold CallPlan.known. cbn [body_inputs fmap list_fmap map zip zip_with fetch].
    case_decide as Heq.
    - intros [= ->]. by left.
    - intros H. right. by apply IH.
  Qed.

  Definition within pins env :=
    ∀ name x, env name = Some x -> x ∈ (pins : list Id).

  Lemma capture_origin table env pins e x :
    within pins env -> covered_by pins (pool_roots table) ->
    CallPlan.capture table env e = Some x -> x ∈ pins.
  Proof.
    intros Henv Hpool. destruct e; cbn [CallPlan.capture]; try discriminate.
    - apply Henv.
    - intros Hx. apply Hpool. unfold pool_roots. apply elem_of_app; left.
      by eapply list_elem_of_lookup_2.
    - intros Hx. apply Hpool. unfold pool_roots. apply elem_of_app; right.
      by eapply list_elem_of_lookup_2.
  Qed.

  Lemma vector_origin table env pins args xs :
    within pins env -> covered_by pins (pool_roots table) ->
    CallPlan.vector table env args = Some xs -> covered_by pins xs.
  Proof.
    intros Henv Hpool. induction args as [|e args IH] in xs |- *.
    - intros [= <-] x Hx. by inversion Hx.
    - cbn [CallPlan.vector]. intros (x & Hx & Hrest)%bind_Some.
      apply fmap_Some in Hrest as (ys & Hy & ->).
      intros z Hz. rewrite elem_of_cons in Hz. destruct Hz as [->|Hz].
      + exact (capture_origin _ _ _ _ _ Henv Hpool Hx).
      + by eapply IH.
  Qed.

  Lemma gather_origins table env pins bs stmt x calls :
    within pins env -> covered_by pins (pool_roots table) ->
    CallPlan.gather table env bs stmt = Some (x,calls) ->
    covered_by pins (x :: Held.inputs calls).
  Proof.
    intros Henv Hpool. induction bs as [|[n rhs] more IH] in env,Henv,calls |- *.
    - destruct stmt as [e]. cbn [CallPlan.gather]. intros (y & Hy & [= -> ->])%fmap_Some.
      intros z Hz. cbn [Held.inputs] in Hz. rewrite elem_of_cons elem_of_nil in Hz.
      destruct Hz as [->|[]].
      exact (capture_origin _ _ _ _ _ Henv Hpool Hy).
    - cbn [CallPlan.gather]. intros ([f xs] & Hcall & Htail)%bind_Some.
      apply fmap_Some in Htail as ([y rest] & Hrest & [= -> ->]).
      have Hnext := IH (CallPlan.mask env n) rest
        (ltac:(intros name z; unfold CallPlan.mask; case_decide; [done|by apply Henv])) Hrest.
      destruct rhs; try discriminate.
      apply bind_Some in Hcall as (fn & Hfn & Hargs).
      apply fmap_Some in Hargs as (ys & Hys & [= -> ->]).
      intros z Hz. cbn [Held.inputs fst snd] in Hz.
      rewrite !elem_of_cons elem_of_app in Hz.
      destruct Hz as [->|[->|[Hz|Hz]]].
      + apply Hnext. by left.
      + exact (capture_origin _ _ _ _ _ Henv Hpool Hfn).
      + exact (vector_origin _ _ _ _ _ Henv Hpool Hys _ Hz).
      + apply Hnext. by right.
  Qed.

  Definition caller_roots (b : local_block Name Id) xs :=
    xs ++ pool_roots (body_pool (returning b)).

  Theorem plan_origins (b : local_block Name Id) xs x calls :
    CallPlan.lower b xs = Some (x,calls) ->
    covered_by (caller_roots b xs) (x :: Held.inputs calls).
  Proof.
    unfold CallPlan.lower. case_bool_decide; last done. intros Hplan.
    eapply gather_origins; last done.
    - intros name y Hy. unfold caller_roots. apply elem_of_app; left. by eapply known_origin.
    - intros y Hy. unfold caller_roots. apply elem_of_app; by right.
  Qed.
End Origins.
