From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression FrameProjection StatementProjection
  ServiceUse StoredForward StoredScan StoredEffects.

(* A caller may use the same lifetime prediction when a binding has
   private state. For each tracked operation, project real outcomes,
   including the new world. No hypothesis that an abstract outcome
   can be realized by the binding is needed for this implication. *)
Module ProjectPrediction.
  Import Forwarding Preview.
  Section Transfer.
    Context {W V Id Q : Type}.
    Variable view : V -> W.
    Variable valid : V -> Prop.
    Variable rel : Q -> W -> Prop.
    Definition related q v := valid v ∧ rel q (view v).

    Lemma returned {A} (a : answer (A * Q)) x v :
      valid v -> predicts rel a x (view v) -> predicts related a x v.
    Proof. destruct a as [[y q]| |]; try done. by intros Hv [-> Hq]. Qed.

    Variable policy : profile Q Id.
    Variable high : expression_runtime W Id.
    Variable low : expression_runtime V Id.
    Hypothesis Hcalls : projects_calls view valid (call_object high) (call_object low).

    Theorem transfer_calls :
      calls_valid policy high rel -> calls_valid policy low related.
    Proof.
      intros H q f xs v y t [Hv Hrel] Hrun.
      destruct (Hcalls _ _ _ _ _ Hrun Hv) as [Ha Ht].
      apply returned; first done. by eapply H.
    Qed.

    (* An unsupported operation already prevents a compact layout.
       Its private implementation need not be supplied to the pass. *)
    Definition tracked := ∀ q request,
      inspect policy q request ≠ Unknown ->
      projects_answer view valid (operation high request) (operation low request).

    Theorem transfer_services :
      tracked -> services_valid policy high rel -> services_valid policy low related.
    Proof.
      intros Hsteps H q req v y t [Hv Hrel] Hrun.
      specialize (Hsteps q req).
      destruct (inspect policy q req) eqn:He; last done;
        destruct (Hsteps ltac:(discriminate) _ _ _ Hv Hrun) as [Ha Ht];
        rewrite -He; apply returned; first [done|by eapply H].
    Qed.

    (* In particular, a service object may implement GetAttr through
       the same stack as ordinary calls. It receives both evaluated
       identities, without any assumption about a global getattr. *)
    Lemma field_by_call service x name :
      (∀ w r t, call_object high service [x;name] w r t <->
        lookup_field high x name w r t) ->
      (∀ v r t, lookup_field low x name v r t <->
        call_object low service [x;name] v r t) ->
      projects_answer view valid (operation high (AttributeRead x name))
        (operation low (AttributeRead x name)).
    Proof.
      intros Hpublic Hprivate v r t Hv Hrun.
      change (lift_value ObjectValue (lookup_field low x name) v r t) in Hrun.
      change (lift_value ObjectValue (lookup_field high x name) (view v) r (view t) ∧ valid t).
      destruct r as [y|e].
      - apply lifted_object_returned in Hrun as (obj & Hread & ->).
        apply Hprivate in Hread. destruct (Hcalls _ _ _ _ _ Hread Hv) as [Ha Ht].
        split; last done. apply lifted_object_returned. exists obj. by apply Hpublic in Ha.
      - rewrite lifted_error Hprivate in Hrun. rewrite lifted_error -Hpublic.
        by eapply Hcalls.
    Qed.
  End Transfer.
End ProjectPrediction.
