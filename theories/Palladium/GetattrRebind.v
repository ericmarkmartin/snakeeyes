From iris.base_logic.lib Require Import iprop.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Attributes Lookup.
From SnakeEyes.Iris Require Import Ownership MethodGraph Size.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects ExpressionFrame
  ExpressionOwnership ExpressionBoundary ExpressionTyping ExpressionFilter FrameTrace BlockRefinement
  GetattrResume RetryGraph GetattrModel GetattrDefault GetattrFallback GetattrProbe GetattrSafety ExpressionSafety
  SavedGlobalModel SavedGlobalGraph SavedGlobalProgram SavedGlobalSupport.

Import AttrSite AttrDefault AttrFallback ProbeSite.

Lemma reinstall_target w :
  <[11 := Some (put_attribute (global_namespace w) target_key 5)]> (binding_heap w) =
    binding_heap PickInstalled.
Proof.
  rewrite /binding_heap insert_insert_eq /global_namespace /put_attribute /= insert_insert_eq.
  done.
Qed.

(* Make the alternative cleanup path concrete. The descriptor first
   replaces global target 5 by 8. Dropping a matched pending exception
   reinstalls 5, which the stack still holds over both transitions. *)
Definition rebound_exit (out : expression_result nat) w := out = Returned (ObjectValue 2) ∧ w = PickInstalled.

Section Graph.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation inputs := (body_inputs (args AbsentField)).
  Local Notation m := (operations false).
  Local Notation core := (graph_runtime binding_heap γ id (global_extra γ)).
  Local Notation policy := (private_roots (global_extra γ)).
  Local Notation support := (supports_expression γ binding_heap policy).
  Local Notation chosen := (checked false false).
  Local Notation lift proof := (lift_value_at ObjectValue _ _ _ _ proof).

  Lemma clear_reinstalls :
    ⊢ clear_matched (is_missing m Attribute) (clear_missing m) core.
  Proof.
    iApply clear_matched_release. iApply release_pending.
    - intros e w. by exists PickInstalled.
    - iIntros (e w t rs ->) "Hs [Hfacts $]".
      have Htable : object_at (binding_heap w) 11 (global_namespace w) by done.
      have Hsaved : live (binding_heap w) 5 by exists (global_plain [6]).
      iMod (traced_put_attribute _ _ _ _ _ target_key _ Htable Hsaved with "[Hs Hfacts]")
        as "H"; first by iFrame.
      by rewrite reinstall_target.
  Qed.

  Lemma default_before_lookup held :
    ⊢ support held PickInstalled (lift_value ObjectValue (fetch false)).
  Proof.
    iApply (supports_equivalent with "[]"); last iApply switch_support.
    intros r t. rewrite (lift (fetch_at false PickInstalled)).
    exact (iff_sym (lift (trigger_at PickInstalled) r t)).
  Qed.

  Lemma name_absent held :
    ⊢ support held EchoInstalled (lift_value ObjectValue (get model Attribute 2 12)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _ (lift (absent_at EchoInstalled))).
    - constructor; first by exists (global_plain []). done.
    - by iIntros (rs) "$ $".
  Qed.

  Lemma checked_cleanup held :
    2 ∈ held ->
    ⊢ support held EchoInstalled (lift_value ObjectValue (call_object chosen 5 [2;12;2])).
  Proof.
    intros Hd. iApply (support_default γ binding_heap (global_extra γ)
      (is_missing m Attribute) (clear_missing m) held EchoInstalled
      (get model Attribute 2 12) 2 Hd with "[] []").
    - iApply clear_reinstalls.
    - iApply name_absent.
  Qed.

  Theorem through_slot_typed :
    expression_typed chosen target_table inputs γ binding_heap policy rebound_exit
      [] code PickInstalled.
  Proof.
    eapply type_name with (x := 12) (key := target_key); first done.
    eapply type_known; [apply target_support|exact (lift (target_at PickInstalled))|].
    eapply type_local with (v := ObjectValue 2); first done.
    eapply type_local with (v := ObjectValue 12); first done.
    eapply type_local with (v := ObjectValue 3); first done.
    eapply type_known; [apply default_before_lookup|exact (lift (fetch_at false PickInstalled))|].
    eapply type_known; [|exact (lift (through_slot false 2))|by constructor].
    apply checked_cleanup. by left.
  Qed.
End Graph.

(* Both profiles are safe. Their difference is observable in the
   binding selected by the next global read. *)
Theorem through_slot_safe :
  let inputs := body_inputs (args AbsentField) in
  adequate (Λ:=expression_machine (checked false false) target_table inputs) NotStuck
    (Evaluating [] code) (PickInstalled,None)
    (expression_exit target_table binding_heap rebound_exit inputs).
Proof.
  apply attr_graph_post; last by intros; apply through_slot_typed.
  constructor; first by exists (global_plain []).
  constructor; first by exists global_receiver.
  constructor; first by exists (global_plain [4;11]).
  constructor; first by exists (global_plain []). done.
Qed.
