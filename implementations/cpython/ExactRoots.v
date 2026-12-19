From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.Iris Require Import Ownership CountedGraph RegisteredHeap RegisteredRoots.
Require SnakeEyes.Iris.RegisteredAlias.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Retain DropContinuation ExactCounts ExactCountUpdate.

Section Roots.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Variable ptr : Id -> loc.
  Local Notation counts := (exact_counts outside fixed ptr).

  Definition exact_state h (w : W) rs err :=
    (whole γ η h w rs err ∗ counts h (with_indicator rs err))%I.

  (* The indicator still owns its own reference. Adding a getter
     result, including an alias of that reference, adds one occurrence. *)
  Lemma exact_acquire h w rs err x :
    live h x -> retainable outside fixed h (with_indicator rs err) x ->
    exact_state h w rs err -∗
    can_retain (ptr x) (root γ x ∗ exact_state h w (register rs (Some x)) err).
  Proof.
    iIntros (Hx Hroom) "[[Hfacts (Hs & Hv & He)] Hcounts]".
    iDestruct (exact_retain _ _ _ _ _ _ Hx Hroom with "Hcounts")
      as (n Hn) "[Hword Hback]".
    iExists n. iFrame "Hword". iSplit; first done. iIntros "Hword".
    iMod ("Hback" with "Hword") as "Hcounts".
    iMod (root_acquire _ _ _ _ Hx with "Hs") as "[Hs Hx]".
    iModIntro. rewrite /exact_state /whole /CountedTransition.counted register_indicator.
    by iFrame.
  Qed.

  Theorem wp_exact_release xdec dealloc h w rs err x :
    shared_after outside fixed h (with_indicator rs err) x ->
    xdecref_entries xdec dealloc -∗ root γ x -∗
    exact_state h w (register rs (Some x)) err -∗
    WP call_ptr xdec (ptr x) {{ _, exact_state h w rs err }}.
  Proof.
    iIntros (Hshared) "Hdec Hx [[Hfacts Hwhole] Hcounts]".
    iAssert (⌜live h x⌝)%I as %Hx.
    { iDestruct "Hwhole" as "[Hs _]". by iApply (root_live with "Hs Hx"). }
    iEval (rewrite register_indicator) in "Hcounts".
    iPoseProof (exact_shared _ _ _ _ _ _ dealloc Hx Hshared with "Hcounts") as "Hrelease".
    iPoseProof (wp_xdec_nonnull with "Hdec Hrelease") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (_) "Hcounts".
    iMod (RegisteredAlias.release γ h η w rs err (Some x) with "Hwhole Hx") as "Hwhole".
    iModIntro. by iFrame.
  Qed.
End Roots.
