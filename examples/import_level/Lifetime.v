From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Objects Weakrefs WeakStorage WeakHandoff
  Modules ImportCache RelativeNames ImportLevel CacheScene ImportScene ByteImportRunner
  ByteImportScene ByteImportSchedule ByteLifetime.
From SnakeEyes.Iris Require Import Ownership CountedTransition ResultObserver ByteLifetime.
From SnakeEyes.CAPI Require Import Unary Reference Exception AsciiConversion Discard.
From SnakeEyes.Examples.ImportLevel Require Import ByteClients Observe.

Section Lifetime.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat),
    !ghost_varG Σ (ImportScene.state * option nat)}.
  Variable runtime : ImportScene.state -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Variable exception_type : ImportScene.state -> nat -> loc.
  Variable top api client occurred drop : loc.
  Local Notation b := (fixture LastOwner).
  Local Notation next := (ByteImportSchedule.delivered LastOwner).
  Local Notation last := (closed LastOwner).
  Local Notation post := (∃ γ η κ, retired_result γ η κ)%I.

  (* At the return from the inner C client the graph still has its
     result root. Consume it only after the C release, against the
     exact state delivered by the decref contract. *)
  Theorem wp_observe_finalizer arg :
    discards b runtime owned exception_type top api client occurred drop -∗
    AsciiConversion.name arg encoded -∗ runtime (initial LastOwner) None -∗
    WP call_ptr client arg.1 {{ v, AsciiConversion.name arg encoded ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime last None ∗
      ⌜ImportScene.slot next = Missing ∧ ImportScene.slot last = New⌝ ∗ post }}.
  Proof.
    iIntros "Hcalls Harg Hw".
    iApply (wp_at_release b runtime owned exception_type top api client occurred drop
      arg encoded (initial LastOwner) transient next
      (λ after,⌜ImportScene.slot next = Missing ∧ ImportScene.slot after = New⌝ ∗ post)%I
      (correct LastOwner) (within_profile LastOwner) (recorded LastOwner)
      with "Hcalls Harg Hw").
    iMod select_result as (γ η κ) "H". iModIntro.
    iIntros (after Hafter). change (after = last) in Hafter. subst after.
    iMod (retire_result with "H") as "H". iModIntro.
    iSplit; first done. iExists γ,η,κ. iExact "H".
  Qed.

  (* The observer is an external participant. Releasing it after the
     client returns balances every remaining ordinary occurrence. *)
  Corollary wp_retired_pair arg :
    discards b runtime owned exception_type top api client occurred drop -∗
    AsciiConversion.name arg encoded -∗ runtime (initial LastOwner) None -∗
    WP call_ptr client arg.1 {{ v, AsciiConversion.name arg encoded ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime last None ∗
      ⌜final_receipt⌝ ∗ ∃ γ η, retired γ transient ∗ retired γ observer ∗
          counted γ (weak_heap (expire cleared observer)) η last ∅ None }}.
  Proof.
    iIntros "Hcalls Harg Hw".
    iPoseProof (wp_observe_finalizer arg with "Hcalls Harg Hw") as "H".
    iApply wp_fupd. iApply (wp_wand with "H").
    iIntros (v) "($ & $ & $ & _ & H)".
    iDestruct "H" as (γ η κ) "H".
    iMod (release_last with "H") as "($ & _ & Hdead & Href & _ & _ & Hw)".
    iModIntro. iExists γ,η. iFrame "Hdead Href Hw".
  Qed.
End Lifetime.
