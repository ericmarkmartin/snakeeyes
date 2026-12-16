From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionEffects ExpressionMachine
  ExpressionOwnership ExpressionBoundary FrameOperands FrameSteps SortServices Block BlockTyping
  RootCoverage Normalize NormalizeState NormalizeLedger NormalizeServices NormalizeTransfer.

Section Body.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable policy : call_policy.
  Local Notation roots := (private_roots extra).

  Lemma services_result table i (env : workspace Name (datum Id)) w :
    binding_services api table γ heap extra policy [] (Expr.Return (read_slot i)) env w.
  Proof.
    intros program (code & Hcode & ->)%fmap_Some.
    apply fmap_Some in Hcode as (j & Hj & ->). by apply no_services.
  Qed.

  (* Covers both standalone computations, which may return scalars,
     and mixed Python bodies with real stack requests. *)
  Theorem normalized_services (b : expression_body Name Id) xs code program w :
    lower_frame b xs = Some code ->
    lower_block (normalize_body b) xs = Some program ->
    services api (body_pool b) (body_inputs xs) γ heap roots policy [] code w ->
    block_services api (body_pool b) γ heap roots policy program (body_inputs xs) w.
  Proof.
    intros Hframe Hblock Hservices.
    destruct (lower_frame_valid _ _ _ Hframe) as (_ & _ & _ & Hinputs & Hemit).
    apply lower_block_iff in Hblock as (_ & _ & Htarget & Hprogram).
    destruct b as [identity names table [e]].
    cbn [normalize_body returning initializers body_locals formals body_pool body_statement]
      in Hinputs,Hemit,Htarget,Hprogram,Hservices |- *.
    pose proof (expression_services api table (zip names (body_inputs xs)) γ heap extra policy
      e code Hemit 0 _ [] (embedded_zip names (body_inputs xs))) as Hplan.
    specialize (Hplan [] w [] (Expr.Return (read_slot (result_slot (normalize e 0))))).
    rewrite !app_nil_r Hinputs in Hplan.
    rewrite -Htarget. refine (Hplan _ Hservices _ program Hprogram).
    - rewrite /tracks Htarget. apply covers_refl.
    - intros after current u _ _ _ _. apply services_result.
  Qed.
End Body.

Section Calls.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Variable original normalized : positional W Id Id.
  Local Notation svc calls :=
    (services (replace_calls api calls) table inputs γ heap roots SharedCalls).

  (* The dispatcher itself handles progress at requests. Replaying
     the surrounding service proof needs only the completed calls. *)
  Lemma project_call_services stack code w :
    (∀ f xs w r t, normalized f xs w r t -> original f xs w r t) ->
    svc original stack code w -> svc normalized stack code w.
  Proof.
    intros Hcalls. induction code as [|op code IH] in stack,w |- *; first done.
    intros [Hsupport Hnext]. split; first by destruct op.
    intros v after Hrun. apply IH, Hnext. destruct op; try exact Hrun.
    rewrite request_effect in Hrun. rewrite request_effect.
    destruct (decode_request _ _) as [[[f xs] rest]|]; last done.
    apply lift_value_exact in Hrun as (r & Hcall & ->). apply lift_value_exact.
    exists r. split; last done. by apply Hcalls.
  Qed.
End Calls.
