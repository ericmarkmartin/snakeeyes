From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Objects Text FrameScopes Evaluation Compilation
  ExpressionRun ExpressionSurface.
From SnakeEyes.Iris Require Import Ownership ExpressionProgram ExpressionSurface.
From SnakeEyes.CAPI Require Import Reference AsciiConversion WithTemporary ObjectCall
  Evaluation Compilation ExpressionClient.
From SnakeEyes.Examples.Compilation Require Import Code Execution.

Section Client.
  Context `{!refinedcG Σ, Countable Id} {S A T : Type}.
  Variable svc : services S A Id T.
  Variable sc : scopes S A Id Id.
  Hypothesis Hfit : matches svc sc.
  Hypothesis Hfields : certified svc sc.
  Variable runtime : S -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client make evaluate drop : loc.
  Local Notation m := (model svc sc).
  Local Notation ev := (engine svc sc).
  Local Notation valid := (valid_defaults ev).
  Local Notation public := (ExpressionRun.project m).
  Local Notation specs p := (ExpressionClient.spec p valid runtime receiver owned client).
  Local Notation runner := (Runtime.ExpressionSurface.run svc).

  Definition external :=
    (fntbl_entry client (impl_client_run evaluate make drop) ∗
      compile_api m runtime owned make ∗ eval_api ev runtime receiver owned evaluate ∗
      decref_spec runtime owned (release (frames ev)) drop ∗ loan receiver owned)%I.

  Lemma equivalence : specs public ⊣⊢ specs (stages svc).
  Proof.
    exact (ExpressionSurface.equivalence svc sc Hfit Hfields runtime name receiver
      (object_binding owned (call client))).
  Qed.

  Lemma client_contract : external -∗ specs public.
  Proof.
    iIntros "(Hfn & Hmake & Heval & Hdrop & Hloan)".
    by iApply (from_api runtime receiver owned client make evaluate drop m
      with "Hfn Hmake Heval Hdrop Hloan").
  Qed.

  Theorem wp_selected p q h a g s out t :
    prepared svc a g s -> runner a g s = (out,t) ->
    external -∗ name p a.1 -∗ name q a.2 -∗ receiver h g -∗ runtime s None -∗
    WP call client (p,q,h) {{ v,name p a.1 ∗ name q a.2 ∗ receiver h g ∗
      new_ref_result runtime owned out t v }}.
  Proof.
    iIntros (Hready Hrun) "Hapi".
    have Hstep := run_ok svc sc Hfit Hfields a g s.
    rewrite Hrun in Hstep.
    iApply (wp_exact public valid runtime receiver owned client p q h a g s out t
      (proj2 (admission svc sc Hfit Hfields a g s) Hready) Hstep).
    by iApply (client_contract with "Hapi").
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Local Notation c := (selected svc).
  Local Notation e := (evaluator_ops svc).

  Theorem wp_with_graph p q h a g s out t :
    prepared svc a g s -> heap_closed pool -> live pool g ->
    ExpressionProgram.supported c e pool -> runner a g s = (out,t) ->
    external -∗ name p a.1 -∗ name q a.2 -∗ receiver h g -∗ runtime s None -∗
    WP call client (p,q,h) {{ v,name p a.1 ∗ name q a.2 ∗ receiver h g ∗
      new_ref_result runtime owned out t v ∗ kept pool g out t }}.
  Proof.
    iIntros (Hready Hclosed Hlive Hsafe Hrun) "Hapi Hp Hq Hg Hw".
    iMod (retained c e pool a g s out t Hclosed Hlive Hsafe Hrun) as "Hgraph".
    iPoseProof (wp_selected p q h a g s out t Hready Hrun with "Hapi Hp Hq Hg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $)". by iFrame.
  Qed.
End Client.
