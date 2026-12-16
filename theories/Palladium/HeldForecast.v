From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame
  ExpressionInterop Block FrameProjection StoredForward HeldLower HeldRefinement.

(* Use the same arity-indexed table as layout selection. A failed or
   unknown prediction gives no alias. Calls themselves are always
   preserved, including the one initializing a learned reference. *)
Section Contracts.
  Context `{Countable Id}.
  Variable entries : Forwarding.rules (Id:=Id).
  Definition result_position : CallPlan.forecast Id :=
    λ f xs, match entries !! (f,length xs) with
    | Some (Forwarding.Argument i) => Some i
    | _ => None
    end.

  Lemma same_prediction f xs :
    CallPlan.learned result_position (f,xs) =
    match Forwarding.predict_call entries (ObjectValue f :: body_inputs xs) with
    | Forwarding.Known (ObjectValue x) => Some x
    | _ => None
    end.
  Proof.
    unfold CallPlan.learned, result_position, body_inputs.
    cbn [fst snd Forwarding.predict_call]. rewrite as_objects_values.
    destruct (entries !! (f,length xs)) as [[i|]|]; try done.
    cbn [mbind option_bind]. by destruct (xs !! i).
  Qed.

  Theorem forwarding_forecast {W} (api : expression_runtime W Id) :
    Forwarding.runtime_fact entries api ->
    CallPlan.faithful result_position (call_object api) (λ _,True).
  Proof.
    intros Hr f xs w y t _ Hcall. split; first done. intros z.
    specialize (Hr _ _ _ _ _ Hcall).
    unfold CallPlan.learned, result_position. cbn [fst snd].
    destruct (entries !! (f,length xs)) as [[i|]|]; try done.
    cbn [mbind option_bind]. by rewrite Hr; intros [= ->].
  Qed.
End Contracts.

Section Simulation.
  Context {W V Id : Type}.
  Variable view : V -> W.
  Variable installed : V -> Prop.
  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Variable rule : CallPlan.forecast Id.
  Variable valid : W -> Prop.
  Hypothesis Hrule : CallPlan.faithful rule (call_object high) valid.
  Hypothesis Hcall : projects_calls view installed (call_object high) (call_object low).

  (* Implementations may carry state private to the binding. Only
     actual successful invocations need to preserve the prediction. *)
  Lemma projected_forecast :
    CallPlan.faithful rule (call_object low) (λ v, installed v ∧ valid (view v)).
  Proof.
    intros f xs v y t [Hi Hv] Hr.
    destruct (Hcall _ _ _ _ _ Hr Hi) as [Hs Ht].
    destruct (Hrule _ _ _ _ _ Hv Hs) as [Hu Ha]. by split.
  Qed.

  Theorem prepared_refinement `{EqDecision Name} (b : local_block Name Id)
      xs x calls mode v post :
    installed v -> valid (view v) ->
    CallPlan.prepare rule b xs = Some (x,calls) ->
    represents_calls view (call_object high) (call_object low) calls v ->
    (evaluate_block high mode b xs (view v) post <->
     evaluate_block low mode b xs v (λ r t, post r (view t))).
  Proof.
    intros Hi Hv Hplan Hstep.
    rewrite (CallPlan.specialized _ _ _ _ _ Hrule _ _ _ _ _ Hv Hplan)
      (CallPlan.specialized _ _ _ _ _ projected_forecast _ _ _ _ _ (conj Hi Hv) Hplan).
    by apply observe_plan.
  Qed.
End Simulation.
