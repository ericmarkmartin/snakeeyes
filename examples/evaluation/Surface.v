From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Objects Tracing FrameScopes Evaluation
  EvalStages EvalProgram EvalSurface.
From SnakeEyes.Iris Require Import Ownership EvalInputs EvalProgram EvalSurface.
From SnakeEyes.CAPI Require Import Reference ObjectCall Evaluation EvalBinding.
From SnakeEyes.Examples.Evaluation Require Import Code Proof Stages.

Section Surface.
  Context `{!refinedcG Σ, Countable Id} {S A : Type}.
  Variable c : callbacks S A Id.
  Variable scopes : FrameScopes.scopes S A Id Id.
  Variable shape_of : S -> Id -> option shape.
  Variable dictionary mapping : S -> Id -> Prop.
  Local Notation model := (Runtime.EvalSurface.model c scopes shape_of dictionary mapping).
  Local Notation admissible := (λ s env,valid model s env Evaluation.empty).

  Variable runtime : S -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client api : loc.

  Lemma eval_equivalence :
    eval_api model runtime receiver owned api ⊣⊢
    compact runtime receiver owned (EvalProgram.public c) admissible api.
  Proof.
    exact (EvalSurface.projection c scopes shape_of dictionary mapping runtime (input receiver)
      (object_binding owned (call_eval api))).
  Qed.

  Theorem wp_exact arg env s out t :
    valid model s env Evaluation.empty -> EvalProgram.run c env s = (out,t) ->
    fntbl_entry client (impl_client_eval api) -∗ eval_api model runtime receiver owned api -∗
    input receiver arg env -∗ runtime s None -∗
    WP call_eval client arg {{ v,input receiver arg env ∗
      new_ref_result runtime owned out t v }}.
  Proof.
    iIntros (Hv Hrun) "Hfn Hapi Harg Hw".
    iEval (rewrite eval_equivalence) in "Hapi".
    iPoseProof (wp_eval_dispatch runtime receiver owned (EvalProgram.public c) admissible
      client api with "Hfn Hapi") as "Hapi".
    iPoseProof (wp_selected runtime receiver owned (EvalProgram.public c) admissible
      client arg env s Hv with "Hapi Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (r u Hstep) "H".
    apply (EvalProgram.run_ok c env s) in Hstep. rewrite Hrun in Hstep.
    destruct Hstep as [-> ->]. done.
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.

  Theorem wp_with_graph arg env s out t :
    valid model s env Evaluation.empty -> heap_closed pool -> rooted pool (occurrences env) ->
    supported c pool -> EvalProgram.run c env s = (out,t) ->
    fntbl_entry client (impl_client_eval api) -∗ eval_api model runtime receiver owned api -∗
    input receiver arg env -∗ runtime s None -∗
    WP call_eval client arg {{ v,input receiver arg env ∗
      new_ref_result runtime owned out t v ∗ kept pool env out t }}.
  Proof.
    iIntros (Hv Hclosed Hroot Hsafe Hrun) "Hfn Hapi Harg Hw".
    iMod (retained c pool env s out t Hclosed Hroot Hsafe Hrun) as "Hgraph".
    iPoseProof (wp_exact arg env s out t Hv Hrun with "Hfn Hapi Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.
End Surface.
