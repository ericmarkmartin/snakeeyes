From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Attributes.
From SnakeEyes.Iris Require Import Ownership MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects ExpressionFrame
  ExpressionOwnership ExpressionTyping ExpressionBoundary FrameTrace GetattrGuard
  GetattrModel GetattrCases CallAgreement SavedGlobalModel SavedGlobalGraph
  SavedGlobalProgram SavedGlobalSupport.

Import AttrSite AttrCaller.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation policy := (private_roots (global_extra γ)).
  Variable valid : bool.
  Variable inputs : list (datum nat).
  Variable post : expression_result nat -> binding_state -> Prop.
  Local Notation typed := (expression_typed (api valid) target_table inputs γ
    binding_heap policy post).
  Local Notation obj := (tagged_exit ObjectValue).

  Lemma type_target w tail :
    typed [ObjectValue (selected_target w)] tail w ->
    typed [] (LoadNameLiteral 0::ResolveGlobal::tail) w.
  Proof.
    intros H. eapply type_name with (x := 12) (key := target_key); first done.
    eapply type_known; [apply target_support|exact (lift_value_at ObjectValue _ _ _ _
      (target_at w))|exact H].
  Qed.

  (* Replacing the namespace field leaves every outside reference
     intact, including the earlier operands of the enclosing call.
     After the first replacement this transition is idempotent. *)
  Lemma type_rebound stack argc tail w out :
    effect_at (instruction_effect (api valid) target_table inputs (InvokeObject argc) stack)
      w (obj out) EchoInstalled ->
    Forall (live (binding_heap EchoInstalled)) (result_roots (obj out)) ->
    match out with
    | Returned v =>
        typed (ObjectValue v :: drop (S argc) stack) tail EchoInstalled
    | Raised e => post (Raised e) EchoInstalled
    end ->
    typed stack (InvokeObject argc::tail) w.
  Proof.
    intros Hat Hlive Hnext. eapply type_known; [|exact Hat|by destruct out].
    iApply (support_graph_operation _ _ _ _ _ _ _ _ Hat Hlive).
    iIntros (rs) "Hs $".
    have Htable : object_at (binding_heap w) 11 (global_namespace w) by done.
    have Htarget : live (binding_heap w) 8 by exists (global_plain []).
    iMod (traced_put_attribute _ _ _ _ _ target_key _ Htable Htarget with "Hs") as "Hs".
    by rewrite binding_change.
  Qed.

  Lemma type_obtain stack tail w :
    inputs !! 1 = Some (ObjectValue 3) ->
    match obtained valid w with
    | Returned n => typed (ObjectValue n :: stack) tail EchoInstalled
    | Raised e => post (Raised e) EchoInstalled
    end ->
    typed stack (ReadLocal 1::InvokeObject 0::tail) w.
  Proof.
    intros Hinput Hnext. eapply type_local; first exact Hinput.
    eapply type_rebound; [exact (lift_value_at ObjectValue _ _ _ _ (fetch_at valid w))| |exact Hnext].
    destruct w,valid; constructor; try done; first [by exists global_receiver|by exists (global_plain [])].
  Qed.
End Typing.

Definition attr_result (answer : api_result nat nat) (r : expression_result nat) w :=
  r = tagged_exit ObjectValue answer ∧ w = EchoInstalled.

Section Caller.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation typed m post := (expression_typed m target_table (body_inputs args) γ
    binding_heap (private_roots (global_extra γ)) post).

  Theorem attr_typed valid w :
    typed (api valid) (attr_result (reply valid w)) [] code w.
  Proof.
    apply type_target. eapply type_local with (v := ObjectValue 2); first done.
    apply type_obtain; first done.
    have Hdec : w = PickAndRaise ∨ w ≠ PickAndRaise by destruct w; naive_solver.
    destruct Hdec as [->|H]; first done.
    have Hinvoke := invoke_at valid w H.
    have Hnext : obtained valid w = Returned (name valid) by destruct w; done.
    rewrite Hnext.
    eapply type_rebound; first exact (lift_value_at ObjectValue _ _ _ _ Hinvoke).
    - destruct w,valid; constructor; try done; first [by exists global_receiver|by exists (global_plain [])].
    - destruct w,valid; try done; by constructor.
  Qed.

  Corollary attr_fast_typed valid w :
    typed (fast valid) (attr_result (reply valid w)) [] code w.
  Proof.
    apply (call_typed_iff (api valid) (Getattr.dispatch binding_strings known (api valid))
      (agrees valid)). apply attr_typed.
  Qed.
End Caller.
