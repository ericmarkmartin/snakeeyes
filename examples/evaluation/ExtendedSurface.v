From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Evaluation FrameScopes
  ExtendedProgram ExtendedSurface EvalScene ExtendedScene ExtendedTrace ExtendedLayout.
From SnakeEyes.Iris Require Import Ownership ExtendedBinding ExtendedInputs
  ExtendedSurface ExtendedExample.
From SnakeEyes.CAPI Require Import Reference ObjectCall Binding Evaluation
  EvalBinding ExtendedBinding.
From SnakeEyes.Examples.Evaluation Require Import Code Proof.
Require SnakeEyes.Examples.Evaluation.Failure SnakeEyes.Examples.Evaluation.Surface.

Section Surface.
  Context `{!refinedcG Σ, Countable Id} {S A : Type}.
  Variable c : callbacks S A Id.
  Variable scopes : FrameScopes.scopes S A Id Id.
  Variable shape_of : S -> Id -> option shape.
  Variable dictionary mapping : S -> Id -> Prop.
  Variable cells : S -> Id -> nat -> Prop.
  Local Notation model := (Runtime.ExtendedSurface.model c scopes shape_of dictionary mapping cells).
  Variable runtime : S -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client api : loc.
  Local Notation inputs := (extended_input receiver).
  Local Notation p := (ExtendedProgram.public c).
  Local Notation checked := (condition model (max_int i32)).

  Lemma extended_projection :
    extended_api model runtime receiver owned api ⊣⊢
    compact_extended runtime receiver owned p checked api.
  Proof.
    exact (ExtendedSurface.projection c scopes shape_of dictionary mapping cells runtime
      inputs (optional_ref owned) (max_int i32) (projected_binding (call_extended api) id)).
  Qed.

  Theorem wp_exact arg env params s out t :
    valid model s env params -> safe_counts (max_int i32) params ->
    ExtendedProgram.run c (env,params) s = (out,t) ->
    fntbl_entry client (impl_client_extended api) -∗
    extended_api model runtime receiver owned api -∗
    inputs arg env params -∗ runtime s None -∗
    WP call_extended client arg {{ v,inputs arg env params ∗
      optional_ref owned (encode_result id None out).1 v ∗ runtime t (pending out) }}.
  Proof.
    iIntros (Hv Hcount Hrun) "Hfn Hapi Harg Hw".
    iEval (rewrite extended_projection) in "Hapi".
    iPoseProof (wp_extended_dispatch runtime receiver owned p checked client api
      with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_selected_extended runtime receiver owned p checked client arg env params s
      (conj Hv Hcount) with "Hclient Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (r u Hstep) "H".
    apply (ExtendedProgram.run_ok c (env,params) s) in Hstep.
    rewrite Hrun in Hstep. by destruct Hstep as [-> ->].
  Qed.

  Local Notation plain := (EvalProgram.public (ExtendedProgram.ordinary c)).
  Local Notation plain_valid := (λ s env,valid model s env Evaluation.empty).

  Lemma ordinary_projection :
    eval_api model runtime receiver owned api ⊣⊢
    compact runtime receiver owned plain plain_valid api.
  Proof.
    exact (ExtendedSurface.ordinary_projection c scopes shape_of dictionary mapping cells
      runtime (input receiver) (object_binding owned (call_eval api))).
  Qed.

  Local Notation previous := (Runtime.EvalSurface.model (ExtendedProgram.ordinary c)
    scopes shape_of dictionary mapping).

  Lemma ordinary_equiv :
    eval_api model runtime receiver owned api ⊣⊢
    eval_api previous runtime receiver owned api.
  Proof.
    rewrite ordinary_projection (Surface.eval_equivalence (ExtendedProgram.ordinary c)
      scopes shape_of dictionary mapping runtime receiver owned api). done.
  Qed.

  Theorem wp_plain arg env s out t :
    valid model s env Evaluation.empty ->
    EvalProgram.run (ExtendedProgram.ordinary c) env s = (out,t) ->
    fntbl_entry client (impl_client_eval api) -∗
    eval_api model runtime receiver owned api -∗
    input receiver arg env -∗ runtime s None -∗
    WP call_eval client arg {{ v,input receiver arg env ∗
      new_ref_result runtime owned out t v }}.
  Proof.
    intros Hv Hrun. rewrite ordinary_equiv.
    exact (SnakeEyes.Examples.Evaluation.Surface.wp_exact (ExtendedProgram.ordinary c) scopes shape_of dictionary mapping
      runtime receiver owned client api arg env s out t Hv Hrun).
  Qed.
End Surface.

Section Scene.
  Context `{!refinedcG Σ}.
  Variable scopes : FrameScopes.scopes scene unit nat nat.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation c := ExtendedScene.services.
  Local Notation inputs := (extended_input receiver).
  Local Notation model := (ExtendedLayout.model scopes).

  Theorem wp_simple arg :
    fntbl_entry client (impl_client_eval api) -∗
    eval_api model runtime receiver owned api -∗
    input receiver arg plain_env -∗ runtime (initial Aliases) None -∗
    WP call_eval client arg {{ v,input receiver arg plain_env ∗
      new_ref_result runtime owned (Returned value) (Scene Aliases None plain_trace) v }}.
  Proof.
    exact (wp_plain c scopes shape_of dictionary mapping cells_at runtime receiver owned
      client api arg plain_env _ _ _ (ordinary_valid scopes _) ordinary_run).
  Qed.

  Theorem wp_case arg k :
    fntbl_entry client (impl_client_extended api) -∗
    extended_api model runtime receiver owned api -∗
    inputs arg env (params k) -∗ runtime (initial k) None -∗
    WP call_extended client arg {{ v,inputs arg env (params k) ∗
      optional_ref owned (encode_result id None (ExtendedTrace.result k)).1 v ∗ runtime (final k) (error k) }}.
  Proof.
    exact (wp_exact c scopes shape_of dictionary mapping cells_at runtime receiver owned
      client api arg env (params k) (initial k) _ _ (accepts scopes _ _)
      (proj2 (Failure.allowed k ∅)) (schedule k)).
  Qed.

  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.

  Theorem wp_both arg k :
    fntbl_entry client (impl_client_extended api) -∗
    extended_api model runtime receiver owned api -∗
    inputs arg env (params k) -∗ runtime (initial k) None -∗
    WP call_extended client arg {{ v,inputs arg env (params k) ∗
      optional_ref owned (encode_result id None (ExtendedTrace.result k)).1 v ∗
      runtime (final k) (error k) ∗ retained k }}.
  Proof.
    iIntros "Hfn Hapi Harg Hw". iMod (ExtendedExample.run k) as "Hgraph".
    iPoseProof (wp_case arg k with "Hfn Hapi Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ $]]". by iFrame.
  Qed.
End Scene.
