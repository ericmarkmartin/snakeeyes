From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing Evaluation CacheProgram
  EvalStages EvalProgram.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition RegisteredResult
  EvalInputs EvalProgram.
From SnakeEyes.CAPI Require Import Reference Evaluation EvalBinding.
From SnakeEyes.Examples.Evaluation Require Import Code Proof.

Section Stages.
  Context `{!refinedcG Σ, Countable Id} {S A : Type}.
  Variable c : callbacks S A Id.
  Variable valid : world S Id -> environment Id -> Prop.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client api : loc.
  Local Notation model := (Runtime.EvalProgram.counted c).
  Local Notation args := (input receiver).

  Definition services :=
    (fntbl_entry client (impl_client_eval api) ∗ compact runtime receiver owned model valid api)%I.
  Definition reply rs out t :=
    new_ref_result runtime owned out (t,register rs (issued Some out)).

  Theorem wp_outcome arg env s rs out t :
    valid (s,rs) env -> EvalProgram.run c env s = (out,t) ->
    services -∗ args arg env -∗ runtime (s,rs) None -∗
    WP call_eval client arg {{ v,args arg env ∗ reply rs out t v }}.
  Proof.
    iIntros (Hv Hrun) "[Hfn Hapi] Harg Hw".
    iPoseProof (wp_eval_dispatch runtime receiver owned model valid client api
      with "Hfn Hapi") as "Hapi".
    iPoseProof (wp_selected runtime receiver owned model valid client arg env (s,rs) Hv
      with "Hapi Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (r last Hstep) "H".
    apply (exact_counted c env s rs _ _ Hrun) in Hstep as [-> ->]. done.
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Local Notation store γ η := (CountedTransition.counted γ pool η).

  (* The model run begins with exactly the logical inputs. Its
     function release on either exit precedes caller receipt of
     the result, a separate occurrence even if the labels agree. *)
  Definition kept env out t :=
    (∃ γ η, group_facts γ (records pool) ∗ resources (root γ) env ∗
      returned γ pool η (occurrences env) out t)%I.

  Lemma retained env s out t :
    heap_closed pool -> rooted pool (occurrences env) ->
    supported c pool -> EvalProgram.run c env s = (out,t) ->
    ⊢ |==> kept env out t.
  Proof.
    iIntros (Hclosed Hroot Hsafe Hrun).
    iMod (EvalInputs.start pool s env Hclosed Hroot) as (γ η) "(Hfacts & Ha & Hw)".
    iMod (EvalProgram.execute c pool γ η (resources (root γ)) env s (occurrences env)
      out t Hsafe Hrun with "Ha Hw") as "[Ha Hr]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem wp_both arg env s rs out t :
    valid (s,rs) env -> heap_closed pool -> rooted pool (occurrences env) ->
    supported c pool -> EvalProgram.run c env s = (out,t) ->
    services -∗ args arg env -∗ runtime (s,rs) None -∗
    WP call_eval client arg {{ v,args arg env ∗ reply rs out t v ∗ kept env out t }}.
  Proof.
    iIntros (Hv Hclosed Hroot Hsafe Hrun) "Hcall Harg Hw".
    iMod (retained env s out t Hclosed Hroot Hsafe Hrun) as "Hmodel".
    iPoseProof (wp_outcome arg env s rs out t Hv Hrun with "Hcall Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.

  Lemma close env out t :
    kept env out t ==∗ ∃ γ η, group_facts γ (records pool) ∗ resources (root γ) env ∗
      store γ η (close_with (Runtime.EvalProgram.release c) out t)
        (occurrences env) (pending out).
  Proof.
    iIntros "H". iDestruct "H" as (γ η) "(Hfacts & Ha & Hr)".
    iMod (release_with γ pool η (Runtime.EvalProgram.release c) (occurrences env) out t
      with "Hr") as "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Stages.
