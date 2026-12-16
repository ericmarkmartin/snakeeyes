From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Length.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionEval
  ExpressionEffects ExpressionRuns ExpressionOwnership ExpressionGraph ExpressionBoundary
  ExpressionTyping ExpressionSafety FrameBoxing FrameMeasure.

(* A standalone caller can return an unboxed measure even when the
   runtime supplies no integer-construction operation at all. The same
   input ledger also works with repeated aliases and other live inputs. *)
Section Scalar.
  Context {W : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation tag := (λ n : length_value (scalar_bound api), ScalarValue (Id:=Id) (length_Z n)).
  Local Notation lang := (expression_machine api table inputs).

  Theorem scalar_observation i x mode w post :
    inputs !! i = Some (ObjectValue x) ->
    expression_observation api table inputs mode
      (Evaluating [] [ReadLocal i;MeasureLength]) (w,None) post <->
    observe_effect mode (raw_length api x) w
      (λ n after, post (Returned (tag n)) (after,None))
      (λ e after, post (Raised e) (after,Some e)).
  Proof.
    intros Hx. have Hread : instruction_effect api table inputs (ReadLocal i) [] =
        succeed (ObjectValue x).
    { change (option_effect (W:=W) (E:=Id) (inputs !! i) = succeed (ObjectValue x)). by rewrite Hx. }
    rewrite expression_invoke Hread observe_success expression_invoke.
    have Hsize : instruction_effect api table inputs MeasureLength [ObjectValue x] =
      lift_value tag (raw_length api x) by done.
    rewrite Hsize observe_lift. apply observe_continues. intros v after.
    by rewrite expression_return.
  Qed.

  Variable heap : W -> object_heap Id.
  Variable post : expression_result Id -> W -> Prop.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Variable reserve : list Id.
  Local Notation held := (input_roots table inputs).

  Theorem scalar_safe i x w :
    inputs !! i = Some (ObjectValue x) ->
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ held) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ γ, scalar_contract γ heap (extra γ) api) ->
    (∀ r after, raw_length api x w r after -> post (tagged_exit tag r) after) ->
    adequate (Λ:=lang) NotStuck (Evaluating [] [ReadLocal i;MeasureLength]) (w,None)
      (expression_exit table heap post inputs).
  Proof.
    intros Hinput Hclosed Hlive Hinit Hspec Hpost. apply (expression_safe _ _ _ _ Σ).
    iMod (bootstrap_graph (heap w) (list_to_set_disj (reserve ++ held)) Hclosed)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    { intros y Hy. rewrite elem_of_list_to_set_disj in Hy.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite roots_from_multiset list_roots_app) in "Hroots".
    iDestruct "Hroots" as "[Hreserve Hheld]".
    iMod (Hinit with "Hfacts Hdead Hreserve") as "He".
    iModIntro. iExists γ, (private_roots (extra γ)). iSplitL.
    - by iApply (recover_ledger with "Hs He Hheld").
    - iPureIntro. by apply (typed_raw_input api table γ heap (extra γ)
        (Hspec γ) inputs i x).
  Qed.
End Scalar.
