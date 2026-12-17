From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Text Evaluation Compilation CompilerModes
  CompilerScene CompilerTrace CompilerFixture.
From SnakeEyes.Iris Require Import Ownership ScalarLoan Publication PrivateReply Compilation
  Realization CompilerAgreement CompilerSurface CompilerExample.
From SnakeEyes.CAPI Require Import Compilation AsciiConversion Reference CompilerModes.
From SnakeEyes.Examples.Compilation Require Import Code Proof Modes Cases.
Require SnakeEyes.Runtime.CacheScene.

Section Fixture.
  Context `{!refinedcG Σ} {A : Type}.
  Variable host : evaluator scene A nat nat.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Local Notation m := (CompilerFixture.interface host).
  Local Notation c := CompilerScene.services.

  Lemma exact_api api :
    compile_api m runtime owned api ⊣⊢ compact (CompilerModes.public c) runtime owned api.
  Proof.
    exact (CompilerSurface.equivalence c (engine host) chars CompilerFixture.name id runtime name mode _
      (surface host) (certified_code host)).
  Qed.

  (* No counted-callback contract is required here. The original API,
     instantiated with this surface, determines the exact final state. *)
  Theorem wp_trace client api k p q :
    fntbl_entry client (impl_client_compile api) -∗ compile_api m runtime owned api -∗
    name p (raw k) -∗ name q (file_bytes k) -∗ runtime (begin k) None -∗
    WP call_compile client (p,q,flag k) {{ v,name p (raw k) ∗ name q (file_bytes k) ∗
      new_ref_result runtime owned (outcome k) (final k) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_compile m runtime owned client api with "Hfn Hapi") as "H".
    iEval (rewrite compile_equiv) in "H".
    iPoseProof (wp_selected (CompilerModes.project m) runtime owned client (flag k)
      (CompilerTrace.request k) p q (raw k) (file_bytes k) (begin k) (decode_flag k)
      with "H Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[[$ $] Hr]".
    iDestruct "Hr" as (r t Hstep) "H".
    apply (compilation host k) in Hstep as [-> ->]. done.
  Qed.

  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation pool := CacheScene.pool.
  Local Notation entry := (CompilerAgreement.logical c pool γ η CAPI.CompilerModes.decode).
  Local Notation inputs := (logical_handle (scalar (Σ:=Σ) (A:=text))).

  Theorem graph_service :
    ⊢ compile_spec m (private_roots γ pool η) inputs mode entry.
  Proof.
    exact (logical_implementation c pool γ η m (stages_ok host) CompilerExample.safe).
  Qed.

  Lemma graph_realizable : realizable entry.
  Proof. exact (Modes.realize c pool γ η). Qed.
End Fixture.
