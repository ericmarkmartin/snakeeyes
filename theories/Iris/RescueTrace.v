From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ContextActions ContextCases ArgsFinalizer
  ArgumentRescue CyclicArguments RescuePass.
From SnakeEyes.Iris Require Import Ownership Reference RootList GraphIndicator
  GraphRoots RegisteredHeap Finalizers CyclicArguments CyclicRescue RescuePass.
Require SnakeEyes.Iris.RegisteredAlias.

(* Temporarily take an incoming exception as the receiver. Reinstall
   the exact root on return. This uses no second occurrence in the
   caller ledger and does not invoke a displaced-exception handler. *)
Section Borrow.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable δ : gname.

  Theorem use_pending (x : Id) (P Q : iProp Σ) :
    (root γ x -∗ error_slot γ δ None -∗ P ==∗ root γ x ∗ error_slot γ δ None ∗ Q) -∗
    error_slot γ δ (Some x) -∗ P ==∗ error_slot γ δ (Some x) ∗ Q.
  Proof.
    iIntros "Haction Hpending HP".
    iPoseProof (run_swap γ δ (Some x) None
      (λ _,error_slot γ δ None ∗ root γ x)%I with "Hpending [] []") as "H"; first done.
    { by iIntros "$ $". }
    iMod (realize_take γ δ tt _ with "H") as (_) "[Hslot Hx]".
    iMod ("Haction" with "Hx Hslot HP") as "(Hx & Hslot & HQ)".
    iPoseProof (run_swap γ δ None (Some x)
      (λ v,⌜v = None⌝ ∗ error_slot γ δ (Some x))%I with "Hslot Hx []") as "H".
    { iIntros "He _". by iFrame. }
    iMod (realize_replace γ δ (Some x) (λ _, error_slot γ δ (Some x)) with "[H]")
      as (_) "Hslot".
    { iApply (Contract.run_wand with "H"). by iIntros (v) "[-> H]". }
    by iFrame.
  Qed.
End Borrow.

Section Driver.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool, !ghost_varG Σ (option nat), !ghost_varG Σ (bool * bool)}.

  (* The incoming indicator owns the caller's source occurrence.
     The payload points to this same source. Saving the indicator
     around each pass preserves that receiver without pinning the
     payload after the context edge is cleared. *)
  Theorem collect_pending twice order :
    ⊢ |==> ∃ γ η κ δ, list_roots γ outside ∗ error_slot γ δ (Some src) ∗
      retired γ old ∗ retired γ payload ∗ Finalizers.finalized κ payload ∗
      ⌜CyclicArguments.path twice order ∧ timing⌝ ∗
      table κ (flags true) ∗ whole γ η ArgumentDisposal.removed result rs None.
  Proof.
    iMod (acquired twice order) as (γ η κ)
      "(Hcaller & Htable & Hold & Hpath & Hans & Hfacts & Hw)".
    iMod (RegisteredAlias.release γ pending η published rs None (Some target)
      with "Hw Hans") as "Hw".
    iEval (rewrite /callers list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "[Hsrc Hcaller]".
    iMod (ghost_var_alloc (Some src)) as (δ) "Herr".
    iMod (ghost_var_alloc (true,false)) as (θ) "Hc".
    set ctl := λ (on busy : bool),ghost_var θ 1 (on,busy).
    iMod (execute γ η κ ctl (error_slot γ δ) Awaiting (Some src)
      with "Hc [Htable Hfacts Hw] [Herr Hsrc]") as (n Hzero) "(Hc & Hs & He)".
    { rewrite /stage /report. by iFrame. }
    { by iFrame. }
    iMod (use_pending γ δ src _ (stage γ η κ Detached) with "[] He Hs") as "[He Hs]".
    { iIntros "Hx He Hs". iMod (detach with "Hs") as "Hs". by iFrame. }
    iMod (execute γ η κ ctl (error_slot γ δ) Detached (Some src)
      with "Hc Hs He") as (m Hone) "(_ & (Htable & Hw & Hdone & Htiming & Hdead) & He)".
    iModIntro. iExists γ,η,κ,δ. iFrame "Hcaller He Hold Hdead Hdone Htable Hw".
    iDestruct "Hpath" as %Hpath. iDestruct "Htiming" as %Htiming. done.
  Qed.
End Driver.
