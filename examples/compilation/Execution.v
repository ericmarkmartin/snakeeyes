From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Tracing FrameScopes
  Evaluation Compilation CacheProgram CompilerStages CompilerProgram EvalProgram
  ExpressionRun ExpressionProgram.
From SnakeEyes.Iris Require Import Ownership Collection ScalarLoan RegisteredStart
  RegisteredResult ExpressionProgram.
From SnakeEyes.CAPI Require Import Reference AsciiConversion WithTemporary Evaluation
  Compilation ExpressionRun ExpressionClient.
From SnakeEyes.Examples.Compilation Require Import Code Proof.

Section Client.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O * O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable client make evaluate drop : loc.

  Theorem staged :
    fntbl_entry client (impl_client_run evaluate make drop) -∗
    make_api p runtime owned make -∗ evaluate_api p valid runtime receiver owned evaluate -∗
    decref_spec runtime owned (release_code p) drop -∗ loan receiver owned -∗
    spec p valid runtime receiver owned client.
  Proof.
    rewrite -projection. iIntros "#Hfn #Hmake #Heval #Hdrop #Hloan !>" (s q h a g w Hv).
    iApply (wp_run_dispatch runtime receiver owned p valid client make evaluate drop s q h a g w
      Hv with "Hfn Hmake Heval Hdrop Hloan").
  Qed.

End Client.

Section Public.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable client make evaluate drop : loc.

  Theorem from_api {A T} (m : compiler W A O E T) :
    let ev := evaluator_model m in
    fntbl_entry client (impl_client_run evaluate make drop) -∗
    compile_api m runtime owned make -∗ eval_api ev runtime receiver owned evaluate -∗
    decref_spec runtime owned (FrameScopes.release (frames ev)) drop -∗ loan receiver owned -∗
    spec (ExpressionRun.project m) (valid_defaults ev) runtime receiver owned client.
  Proof.
    iIntros (ev) "Hfn Hmake Heval Hdrop Hloan".
    iPoseProof (make_projection m runtime owned make with "Hmake") as "Hmake".
    iPoseProof (evaluate_projection m runtime receiver owned evaluate with "Heval") as "Heval".
    by iApply (staged (ExpressionRun.project m) (valid_defaults ev) with "Hfn Hmake Heval Hdrop Hloan").
  Qed.
End Public.

Section Execution.
  Context `{!refinedcG Σ, Countable Id} {S A T : Type}.
  Variable c : CompilerProgram.callbacks S Id T.
  Variable e : EvalProgram.callbacks S A Id.
  Variable valid : world S Id -> Id * Id -> Prop.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client : loc.
  Local Notation model := (Runtime.ExpressionProgram.counted c e).
  Local Notation runner := (Runtime.ExpressionProgram.run c e).
  Local Notation api := (spec model valid runtime receiver owned client).
  Local Notation result rs out t :=
    (new_ref_result runtime owned out (t,register rs (issued Some out))).

  Definition valid_after a g s (rs : gmultiset Id) :=
    ∀ co u,CompilerProgram.run c a s = (Returned co,u) -> valid (u,rs ⊎ {[+ co +]}) (co,g).

  Theorem wp_outcome p q h a g s rs out t :
    valid_after a g s rs -> runner a g s = (out,t) ->
    api -∗ name p a.1 -∗ name q a.2 -∗ receiver h g -∗ runtime (s,rs) None -∗
    WP call client (p,q,h) {{ v,name p a.1 ∗ name q a.2 ∗ receiver h g ∗ result rs out t v }}.
  Proof.
    intros Hv Hrun. exact (wp_exact model valid runtime receiver owned client p q h a g (s,rs)
      out _ (proj2 (ready_counted c e valid a g s rs) Hv)
      (ExpressionProgram.exact_counted c e a g s rs out t Hrun)).
  Qed.

  Theorem wp_compile_error p q h a g s rs err t :
    CompilerProgram.run c a s = (Raised err,t) ->
    api -∗ name p a.1 -∗ name q a.2 -∗ receiver h g -∗ runtime (s,rs) None -∗
    WP call client (p,q,h) {{ v,name p a.1 ∗ name q a.2 ∗ receiver h g ∗
      (⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (t,rs) (Some err)) }}.
  Proof.
    intros Hfail.
    refine (wp_outcome p q h a g s rs _ _ _ (compile_error c e a g s err t Hfail)).
    intros co u. by rewrite Hfail.
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Local Notation safe := (ExpressionProgram.supported c e pool).
  Definition kept g out t :=
    (∃ γ η,group_facts γ (records pool) ∗ root γ g ∗ returned γ pool η {[+ g +]} out t)%I.

  (* Only globals is owned on entry. Source and filename are scalar
     inputs to the independent graph run. *)
  Lemma retained a g s out t :
    heap_closed pool -> live pool g -> safe -> runner a g s = (out,t) ->
    ⊢ |==> kept g out t.
  Proof.
    iIntros (Hclosed Hlive Hsafe Hrun).
    iMod (start_one pool s g Hclosed Hlive) as (γ η) "(Hfacts & Hg & Hw)".
    iMod (ExpressionProgram.execute c e pool γ η scalar a g s {[+ g +]} out t Hsafe Hrun
      with "[Hg] Hw") as "[[_ Hg] Hr]"; first by iFrame.
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem wp_both p q h a g s rs out t :
    valid_after a g s rs -> heap_closed pool -> live pool g -> safe ->
    runner a g s = (out,t) ->
    api -∗ name p a.1 -∗ name q a.2 -∗ receiver h g -∗ runtime (s,rs) None -∗
    WP call client (p,q,h) {{ v,name p a.1 ∗ name q a.2 ∗ receiver h g ∗ result rs out t v ∗
      kept g out t }}.
  Proof.
    iIntros (Hv Hclosed Hlive Hsafe Hrun) "Hapi Hp Hq Hg Hw".
    iMod (retained a g s out t Hclosed Hlive Hsafe Hrun) as "Hgraph".
    iPoseProof (wp_outcome p q h a g s rs out t Hv Hrun with "Hapi Hp Hq Hg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $)". by iFrame.
  Qed.
End Execution.
