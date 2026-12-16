From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionEval Block HeldCalls HeldLower.

(* A bidirectional refinement for a checked plan. The caller can
   observe public outcomes and worlds. Every such result must have
   some realization, even if the private state has several possible
   evolutions. The obligation for the next request is needed only
   after a reachable success. *)
Section Transfer.
  Context {W V Id : Type}.
  Variable view : V -> W.
  Variable source : positional W Id Id.
  Variable target : positional V Id Id.

  Definition answers_at f xs v :=
    ∀ r w, source f xs (view v) r w <->
      ∃ t, target f xs v r t ∧ view t = w.

  Fixpoint represents_calls (calls : list (Held.request Id)) v :=
    match calls with
    | [] => True
    | (f,xs)::rest => answers_at f xs v ∧
        ∀ y t, target f xs v (Returned y) t -> represents_calls rest t
    end.

  Lemma observe_request mode f xs v k (k' : Id -> V -> Prop) fail :
    answers_at f xs v ->
    (∀ y t, target f xs v (Returned y) t -> (k y (view t) <-> k' y t)) ->
    observe_effect mode (source f xs) (view v) k fail <->
    observe_effect mode (target f xs) v k' (λ e t, fail e (view t)).
  Proof.
    intros Hstep Hnext.
    have Hpost r t : target f xs v r t ->
        (dispatch_exit k fail r (view t) <-> dispatch_exit k' (λ e u, fail e (view u)) r t).
    { destruct r; [apply Hnext|done]. }
    destruct mode; split.
    - intros (r & w & Hr & H). apply Hstep in Hr as (t & Ht & <-).
      exists r,t. split; first done. by apply Hpost.
    - intros (r & t & Ht & H). exists r,(view t). split.
      + apply Hstep. by exists t.
      + by apply Hpost.
    - intros [(r & w & Hr) Hall]. apply Hstep in Hr as (t & Ht & <-).
      split; first by exists r,t.
      intros out u Hun. apply Hpost; first done. apply Hall,Hstep. by exists u.
    - intros [(r & t & Ht) Hall]. split.
      + exists r,(view t). apply Hstep. by exists t.
      + intros out w Hr. apply Hstep in Hr as (u & Hun & <-).
        apply Hpost; first done. by apply Hall.
  Qed.

  Theorem observe_plan mode x calls saved v post :
    represents_calls calls v ->
    CallPlan.observe source x mode calls saved (view v) post <->
    CallPlan.observe target x mode calls saved v (λ out t, post out (view t)).
  Proof.
    induction calls as [|[f xs] rest IH] in v,saved |- *; first done.
    intros [Hstep Hnext]. cbn [CallPlan.observe].
    apply observe_request; first done. intros y t H. by apply IH, (Hnext y).
  Qed.
End Transfer.

Theorem plan_refinement `{EqDecision Name} {W V Id}
    (view : V -> W) (high : expression_runtime W Id) (low : expression_runtime V Id)
    (b : local_block Name Id) xs x calls mode v post :
  CallPlan.lower b xs = Some (x,calls) ->
  represents_calls view (call_object high) (call_object low) calls v ->
  (evaluate_block high mode b xs (view v) post <->
   evaluate_block low mode b xs v (λ r t, post r (view t))).
Proof.
  intros Hplan Hstep. rewrite !(CallPlan.lower_checked _ _ _ _ _ _ _ _ Hplan).
  by apply observe_plan.
Qed.
