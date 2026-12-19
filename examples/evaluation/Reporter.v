From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result CacheProgram EvalScene ExtendedScene
  ExtendedTrace CheckedTrace EvaluationErrors.
From SnakeEyes.Iris Require Import Ownership RootList RegisteredReply RegisteredResult
  ExtendedCoverage ExtendedShared ExtendedPool.
From SnakeEyes.CAPI Require Import Evaluation Reference HandleTable HandleDrop
  CountedReply ExtendedFraction ExtendedReporter RegisteredTake.
From SnakeEyes.Examples.Evaluation Require Import Code Proof.
Require SnakeEyes.Examples.Evaluation.Failure.

Section Reporter.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable client api lookup report take : loc.
  Local Notation pool := diagnostic_pool.
  Local Notation ordinary := (registered γ pool η).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation held k := (list_roots γ (shared k)).
  Local Notation rs k := (initial_roots k).
  Local Notation args k := (ExtendedScene.input k).
  Local Notation fn := (impl_client_checked_extended report lookup api).

  Definition services k := entries ExtendedScene.services pool γ η tab (shared k)
    Failure.permitted diagnose fn client api lookup report.

  Theorem wp_case a k q :
    services k -∗ words tab q a (args k) -∗ held k -∗ ordinary (initial k,rs k) None -∗
    WP call_extended client a {{ v,words tab q a (args k) ∗ held k ∗
      tested tab (outcome k) v ∗ returned γ pool η (rs k) (outcome k) (final k) }}.
  Proof.
    exact (wp_program ExtendedScene.services pool γ η tab (shared k) Failure.permitted
      diagnose q fn client api lookup report a (args k) (initial k) (rs k) (outcome k)
      (final k) safe reporter (checked_shape api lookup report) (Failure.allowed k _)
      (protects _) (CheckedTrace.schedule k)).
  Qed.

  (* The generated client stops with its error pending. Its caller
     can then borrow the class, take the instance and check the now
     empty indicator. Only the getter transfers a root. *)
  Definition inspect_failure a q k e cls v : iProp Σ :=
    (words tab q a (args k) ∗ held k ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
     WP Call (Val lookup) [] {{ t,⌜val_to_loc t = Some (address tab cls) ∧
                                  (address tab cls).2 ≠ 0⌝ ∗
       WP Call (Val take) [] {{ u,optional_ref owned (Some e) u ∗
         WP Call (Val lookup) [] {{ z,⌜val_to_loc z = Some NULL_loc⌝ ∗
           ordinary (final k,rs k ⊎ {[+ e +]}) None }} }} }})%I.

  Theorem wp_after a k q e cls :
    outcome k = Raised e -> (e,cls) ∈ error_types ->
    services k -∗ transfers (S:=scene) γ pool η tab take -∗
    words tab q a (args k) -∗ held k -∗ ordinary (initial k,rs k) None -∗
    WP call_extended client a {{ inspect_failure a q k e cls }}.
  Proof.
    iIntros (Hout Hclass) "(Hfn & Hbody & Htest & #Hprobe & Hreport) Htake Ha Hloans Hw".
    iPoseProof (wp_case a k q with "[Hfn Hbody Htest Hreport] Ha Hloans Hw") as "H".
    { by iFrame "Hfn Hbody Htest Hreport Hprobe". }
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & Htested & Hr)".
    iEval (rewrite Hout) in "Htested". iEval (rewrite Hout) in "Hr".
    iDestruct "Htested" as "[$ _]". iDestruct "Hr" as "[_ Hw]".
    rewrite -(class_of_pending e cls Hclass).
    by iApply (wp_inspect γ pool η tab take lookup (final k) (rs k) (Some e)
      with "Htake Hprobe Hw").
  Qed.

  Theorem wp_no_storage a q :
    let k := NoStorage in
    services k -∗ transfers (S:=scene) γ pool η tab take -∗
    words tab q a (args k) -∗ held k -∗ ordinary (initial k,rs k) None -∗
    WP call_extended client a {{ inspect_failure a q k memory_error memory_class }}.
  Proof. intros k. apply wp_after; [done|by left]. Qed.

  Theorem wp_duplicate a q :
    let k := Duplicate in
    services k -∗ transfers (S:=scene) γ pool η tab take -∗
    words tab q a (args k) -∗ held k -∗ ordinary (initial k,rs k) None -∗
    WP call_extended client a {{ inspect_failure a q k arity_error arity_class }}.
  Proof. intros k. apply wp_after; [done|right; by left]. Qed.
End Reporter.
