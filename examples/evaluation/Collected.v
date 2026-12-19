From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing EvalScene CacheProgram
  EvaluationErrors ExtendedScene.
From SnakeEyes.Iris Require Import Ownership Collection RootList RegisteredReply Methods
  GraphIndicator ExtendedShared RootRelease RetryCollection.
From SnakeEyes.CAPI Require Import HandleTable HandleDrop RegisteredTake CountedReply RootPointer
  RetryCapture.
From SnakeEyes.Examples.Evaluation Require Import Code Retry.
From SnakeEyes.Runtime Require Import RetryScene.

Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable client checked take api probe report values keys dest : loc.
  Local Notation pool := diagnostic_pool.
  Local Notation rs := (initial_roots Aliases).
  Local Notation loans := (list_roots γ (shared Aliases)).
  Local Notation current := (registered γ pool η).
  Local Notation services := (service γ η tab checked api probe report).
  Local Notation calls := (Retry.run tab client values keys dest).
  Local Notation inputs := (storage tab values keys).
  Local Notation returned := (frame γ tab values keys).
  Local Notation facts := (group_facts γ (records pool)).
  Local Notation bytes := (⌜has_layout_loc dest void*⌝ ∗ dest ↦|void*|)%I.

  Definition inspect t :=
    (WP Call (Val probe) [] {{ u,
      ⌜val_to_loc u = Some (location tab (option_map (pending_class pool) (pending (answer t))))⌝ ∗
      RootPointer.checked u ∗
      observed γ η pool (register rs (issued Some (answer t))) (pending (answer t)) (resume t) }})%I.

  (* This continuation belongs to the caller. Reclaiming the saved
     instance does not permit another read of its pointer. The class
     probe uses the interpreter's independent pending occurrence. *)
  Definition collected t v :=
    (returned ∗ tested tab (answer t) v ∗
      (facts ==∗ bytes ∗ retired_facts γ (released t) ∗
        success_refs (root γ) (answer t) ∗ inspect t))%I.

  Theorem wp_collect t old :
    fntbl_entry client (impl_client_retry_keywords take checked) -∗
    services t -∗ transfers (S:=scene) γ pool η tab take -∗
    slot tab dest old None -∗ inputs (before t) -∗ loans -∗ current (start t,rs) None -∗
    WP calls t {{ collected t }}.
  Proof.
    iIntros "Hfn #Hservice Htake Hslot Ha Hloans Hw".
    iPoseProof (wp_retry γ η tab client checked take api probe report values keys dest
      t old with "Hfn Hservice Htake Hslot Ha Hloans Hw") as "H".
    iDestruct "Hservice" as "(_ & _ & _ & #Hprobe & _)".
    iApply (wp_wand with "H"). iIntros (v) "(Hword & $ & $ & Hr) Hfacts".
    iDestruct (slot_bytes with "Hword") as "[Hloc Hcell]".
    iMod (RetryCollection.collect γ η t with "Hfacts Hr") as "[[$ H] $]".
    iModIntro. iSplitL "Hloc Hcell"; first by iFrame.
    iApply (wp_wand with "(Hprobe H)"). iIntros (u) "H".
    iDestruct "H" as (cls Hu) "($ & %Heq & $)".
    by subst cls.
  Qed.

  Corollary wp_after_correction old :
    let t := RaisesAfterCorrection in
    fntbl_entry client (impl_client_retry_keywords take checked) -∗
    services t -∗ transfers (S:=scene) γ pool η tab take -∗
    slot tab dest old None -∗ inputs Duplicate -∗ loans -∗ current (start t,rs) None -∗
    WP calls t {{ v,returned ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      (facts ==∗ bytes ∗ retired γ arity_error ∗ retired γ arity_class ∗
        WP Call (Val probe) [] {{ u,
          ⌜val_to_loc u = Some (address tab body_class)⌝ ∗ RootPointer.checked u ∗
          observed γ η pool rs (Some body_error) (resume t) }}) }}.
  Proof.
    iIntros (t) "Hfn Hservice Htake Hslot Ha Hloans Hw".
    iPoseProof (wp_collect t old with "Hfn Hservice Htake Hslot Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [$ _] & H) Hfacts".
    iMod ("H" with "Hfacts") as "($ & #Hd & _ & Hprobe)".
    iModIntro. iSplit; first by iApply (retired_member _ _ _ _ (proj1 separate) with "Hd").
    iSplit; first by iApply (retired_member _ _ _ _ (proj1 (proj2 separate)) with "Hd").
    rewrite -body_kind. iExact "Hprobe".
  Qed.
End Client.
