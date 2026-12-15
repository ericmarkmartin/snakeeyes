From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing Result Finalizers.
From SnakeEyes.Iris Require Import Contract Ownership Allocation Reference Collection Tracing
  Finalizers FinalizerCalls.

(* Example abstract bindings. The callback retains a reference to
   its receiver and then raises an exception represented by that same
   identity. The reporter consumes the independent exception root. *)
Section Resurrection.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool, !ghost_varG Σ (option Id)}.
  Implicit Types (γ : object_names) (κ δ : gname) (w : finalizer_world Id) (x : Id).

  Definition keep w x := FinalizerWorld (graph w) (roots w ⊎ {[+ x +]}) (finalizers w).

  Definition raising : finalizer_ops Id Id :=
    FinalizerOps (λ x w out after, out = Raised x /\ after = keep (keep w x) x)
      (λ _ err w after, after = finish w err).

  Lemma raised_and_kept w x after :
    finalize_one raising x w after -> after = start w x.
  Proof.
    intros (_ & returned & (out & mid & [-> ->] & Hreport) & _ & _ & ->).
    simpl in Hreport. subst returned.
    rewrite /finish /keep /start /=. f_equal. multiset_solver.
  Qed.

  Definition indicator δ (err : option Id) : iProp Σ := ghost_var δ 1 err.

  Definition saving δ : binding Σ unit (option Id).
  Proof.
    refine {| run := λ _ Φ, (∃ old, indicator δ old ∗ (indicator δ None -∗ Φ old))%I |}.
    iIntros (u Φ Ψ) "H Hk". iDestruct "H" as (old) "[Hold H]".
    iExists old. iFrame. iIntros "Hnone". iApply ("Hk" with "(H Hnone)").
  Defined.

  Definition restoring δ : binding Σ (option Id) unit.
  Proof.
    refine {| run := λ old Φ, (indicator δ None ∗ (indicator δ old -∗ Φ tt))%I |}.
    iIntros (old Φ Ψ) "[$ H] Hk Hold". iApply ("Hk" with "(H Hold)").
  Defined.

  Definition raise_self γ : binding Σ Id (api_result unit Id).
  Proof.
    refine {| run := λ x Φ, (|==> root γ x ∗ Φ (Raised x))%I |}.
    iIntros (x Φ Ψ) "H Hk". iMod "H" as "[$ H]". iModIntro. iApply ("Hk" with "H").
  Defined.

  Definition report_self : binding Σ Id unit.
  Proof.
    refine {| run := λ _ Φ, (|==> Φ tt)%I |}.
    iIntros (x Φ Ψ) "H Hk". iMod "H". iModIntro. iApply ("Hk" with "H").
  Defined.

  Lemma retain_receiver γ κ w x :
    finalizer_store γ κ w -∗ root γ x ==∗
    finalizer_store γ κ (keep w x) ∗ root γ x ∗ root γ x.
  Proof.
    iIntros "([Hs Hfacts] & Hregistry & %Hlive) Hx".
    iMod (root_duplicate with "Hs Hx") as "(Hs & Hx & Hnew)". iModIntro.
    rewrite /finalizer_store /tracing_state /keep /=. by iFrame.
  Qed.

  Lemma raise_self_spec γ κ δ :
    ⊢ invoke_spec raising γ κ id (indicator δ) (raise_self γ).
  Proof.
    iIntros "!#" (x w) "_ Hx Hs Hslot".
    iMod (retain_receiver with "Hs Hx") as "(Hs & Hx & Hkept)".
    iMod (retain_receiver with "Hs Hx") as "(Hs & Hx & Herr)".
    iMod (ghost_var_update (Some x) with "Hslot") as "Hslot".
    iModIntro. iFrame "Hkept". iExists (keep (keep w x) x).
    by iFrame.
  Qed.

  Lemma report_self_spec γ κ δ :
    ⊢ report_spec raising γ κ id (indicator δ) report_self.
  Proof.
    iIntros "!#" (x e w) "_ Hx Hs Hslot Herr".
    iMod (end_callback γ κ w e with "Hs Herr") as "Hs".
    iMod (ghost_var_update (None : option Id) with "Hslot") as "Hslot".
    iModIntro. iExists (finish w e). by iFrame.
  Qed.

  Theorem resurrect_once γ κ δ w x old :
    armed w x -> finalizer_store γ κ w -∗ indicator δ old -∗ indicator_root γ id old ==∗
    root γ x ∗ finalizer_store γ κ (start w x) ∗ finalized κ x ∗
    indicator δ old ∗ indicator_root γ id old ∗ ⌜finalize_one raising x w (start w x)⌝.
  Proof.
    iIntros (Harmed) "Hs Hslot Hold".
    iMod (run_finalizer raising γ κ id (indicator δ) (saving δ) (raise_self γ)
      report_self (restoring δ) x w old Harmed with "[] [] [] [] Hs Hslot Hold") as "H".
    { iIntros "!#" (err) "Herr". iExists err. iFrame. by iIntros "$". }
    { iApply raise_self_spec. }
    { iApply report_self_spec. }
    { iIntros "!#" (err) "$". by iIntros "$". }
    iDestruct "H" as (saved) "[Hsaved H]".
    iMod (ghost_var_update (None : option Id) with "Hsaved") as "Hnone".
    iMod ("H" with "Hnone") as "[Hretained H]".
    iMod "H" as "[Hnone Hrestore]".
    iMod (ghost_var_update saved with "Hnone") as "Hsaved".
    iMod ("Hrestore" with "Hsaved") as (after Hstep) "H".
    have Heq := raised_and_kept w x after Hstep. subst after. iModIntro.
    iFrame "Hretained". iDestruct "H" as "($ & $ & $ & $)". done.
  Qed.
End Resurrection.
