From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram ContextEdge ContextActions
  ContextCases ArgumentSwap ArgsFinalizer ArgumentOrder ArgumentRescue.
Require SnakeEyes.Runtime.Finalizers SnakeEyes.Runtime.DirectFinalization.
From SnakeEyes.Iris Require Import Ownership Collection Tracing RegisteredHeap
  Finalizers DirectFinalization ArgumentOrder.
Require SnakeEyes.Iris.RegisteredEdge SnakeEyes.Iris.RegisteredAlias
  SnakeEyes.Iris.ArgsTeardown SnakeEyes.Iris.ArgsFinalizer.

(* The same finalizer registry is threaded from allocation through
   retirement. The only change to its flag is upon method return. *)
Section Rescue.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation at_stage := (ArgumentOrder.state γ η).
  Local Notation extra order := (register (ledger order) (Some payload)).
  Local Notation setup order := (whole γ η active published (extra order) None).
  Local Notation marked order := (whole γ η linked disposed (extra order) None).

  Lemma initialize twice :
    at_stage (initial twice) ==∗ ∃ κ,table κ (flags false) ∗ at_stage (initial twice).
  Proof.
    iIntros "(Hfacts & Hs & Hv & He)".
    iMod (allocate_registry γ (before twice) rs with "[Hs Hfacts]")
      as (κ) "Hs"; first by iFrame.
    iMod (arm_finalizer γ κ (initial_world twice) payload eq_refl (present_initial twice)
      with "Hs") as "([Hs Hfacts] & Htable & _)".
    iModIntro. iExists κ. iFrame "Htable". by iFrame.
  Qed.

  Variable κ : gname.

  Definition entry order :=
    DirectFinalization.bit (DirectFinalization.enter (ready_world order) payload) payload = false ∧
    ¬DirectFinalization.eligible (DirectFinalization.enter (ready_world order) payload) payload.
  Definition exit order :=
    DirectFinalization.bit (DirectFinalization.stamp (callback_world order) payload)
      payload = true ∧ ¬Finalizers.armed
        (DirectFinalization.stamp (callback_world order) payload) payload.

  (* The last detached item root leaves the ledger. Direct entry
     supplies the callback's independent temporary protection. *)
  Lemma enter order :
    table κ (flags false) -∗ root γ payload -∗ setup order ==∗
    table κ (flags false) ∗ root γ payload ∗ setup order ∗ ⌜entry order⌝.
  Proof.
    iIntros "Htable Hx [Hfacts Hw]".
    iMod (RegisteredAlias.release γ active η published (ledger order) None
      (Some payload) with "Hw Hx") as "(Hs & Hv & He)".
    iMod (begin_direct γ κ (ready_world order) payload (begin_ready order)
      with "[Hs Hfacts Htable]") as "(([Hs Hfacts] & Htable & _) & $ & $)".
    - iSplitL "Hs Hfacts"; first by iFrame.
      iSplitL "Htable"; first done. iPureIntro. apply armed_live. done.
    - iModIntro. iFrame "Htable". by iFrame.
  Qed.

  (* The arguments and spare fields point at the same tuple.
     Publishing into the middle slot keeps both occurrences intact. *)
  Lemma publish order :
    root γ payload -∗ setup order ==∗ root γ payload ∗ marked order.
  Proof.
    iIntros "Hx Hw".
    iMod (ArgsFinalizer.replace_at (ledger order) γ η with "Hw") as "Hw".
    iApply (RegisteredEdge.publish γ η linked src descriptor [spare] [spare] payload
      (proj1 owner_shape) eq_refl disposed (extra order) None with "Hx [Hw]").
    by rewrite (proj2 owner_shape).
  Qed.

  Lemma returned order :
    table κ (flags false) -∗ root γ payload -∗ marked order ==∗
    table κ (flags true) ∗ finalized κ payload ∗ at_stage (resumed order) ∗ ⌜exit order⌝.
  Proof.
    iIntros "Htable Hx (Hfacts & Hs & Hv & He)".
    iMod (stamp_direct γ κ (callback_world order) payload (proj1 (during order))
      with "[Hs Hfacts Htable] Hx") as "(([Hs Hfacts] & Htable & _) & Hx & $ & $)".
    - iSplitL "Hs Hfacts"; first by iFrame.
      iSplitL "Htable"; first done. iPureIntro. apply armed_live. done.
    - iSplitL "Htable"; first done.
      iApply (ArgsFinalizer.finish_at (ledger order) γ η linked_site with "[Hs Hfacts Hv He] Hx").
      by iFrame.
  Qed.

  Definition receipt order :=
    (retired γ old ∗ table κ (flags true) ∗ finalized κ payload ∗
      ⌜entry order ∧ exit order⌝)%I.

  Theorem transfer twice order :
    table κ (flags false) -∗ root γ old -∗ at_stage (awaiting twice order) ==∗
    receipt order ∗ at_stage (resumed order).
  Proof.
    iIntros "Htable Hold Hw".
    iMod (ArgsTeardown.unpack_in twice (ledger order) γ η (last_tuple order twice)
      with "Hw Hold") as "(Hw & Hold & Hitems)".
    iMod (ArgsTeardown.schedule_in twice (ledger order) γ η (last_payload order)
      with "Hw Hitems") as "[Hw Hx]".
    iMod (enter order with "Htable Hx Hw") as "(Htable & Hx & Hw & %He)".
    iMod (publish order with "Hx Hw") as "[Hx Hw]".
    iMod (returned order with "Htable Hx Hw") as "(Htable & Hdone & Hw & %Hr)".
    rewrite /receipt. by iFrame.
  Qed.
End Rescue.
