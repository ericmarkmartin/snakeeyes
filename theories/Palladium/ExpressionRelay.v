From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionTyping ExpressionFrame ExpressionNest ExpressionCalls
  ExpressionEcho.

(* A Python caller evaluates return relay(x). The native entry calls x()
   and transfers its owned result or exception. The nested operation here
   is an execution of a checked Python frame, with an independently chosen
   runtime for the operations inside that frame. *)
Section Relay.
  Context `{EqDecision Name} {W Frame : Type} `{Countable Id, !objectsG Σ Id}.
  Variable identify : Id -> W -> destination Frame callback.
  Variable execute : Frame -> positional W Id Id.
  Variable fallback : positional W Id Id.
  Variable api callee : expression_runtime W Id.
  Variable body : expression_body Name Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable outer inner : root_policy Σ W Id.
  Local Notation m := (registry identify execute fallback).
  Local Notation table := (Pools (Id:=Id) [] []).
  Local Notation run := (frame_execution body callee []).
  Hypothesis Hapi : call_object api = call m.

  Theorem type_relay f x key kept code w frame_post post :
    identify f w = NativeEntry Relay ->
    identify x w = PythonFrame key ->
    (∀ out after, execute key x [] w out after <-> run w out after) ->
    suspend γ heap outer inner [code_identity body;x;f;f;x] kept ->
    lower_frame body [] = Some code ->
    Forall (live (heap w)) (body_roots body) ->
    expression_typed callee (body_pool body) [] γ heap inner frame_post [] code w ->
    (∀ r after, frame_post r after -> object_exit r) ->
    (∀ out after, run w out after -> post (tagged_exit ObjectValue out) after) ->
    expression_typed api table (caller_inputs f x) γ heap outer post [] caller_code w.
  Proof.
    intros Hf Hx Hbody Hsave Hlower Hlive Hty Hobj Hpost.
    have Heq (out : api_result Id Id) after :
      call m f [x] w out after <-> run w out after.
    { rewrite (reenter_python _ _ _ _ _ _ key _ _ Hf Hx). by apply Hbody. }
    apply (type_local_call m γ heap api Hapi).
    - eapply (support_nested_call callee body [] γ heap inner);
        [exact Hsave|exact Hlower|exact Hlive| |exact Hty|exact Hobj|exact Heq].
      by intros y Hy; apply not_elem_of_nil in Hy.
    - intros out after Hrun. by apply Hpost, Heq.
  Qed.
End Relay.
