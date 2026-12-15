From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects LengthConversion.

(* Cleanup may run user code. Only resources independent of the
   intermediate world are carried past it. The release observes and
   preserves the indicator belonging to the operation's actual exit. *)
Section Cleanup.
  Context {Σ : gFunctors} {W O E B : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable drop : binding Σ O unit.
  Variable use : binding Σ O (api_result B E).
  Implicit Types P : api_result B E -> iProp Σ.

  Lemma run_and_drop x action w P :
    drop_value_spec runtime hold release drop -∗
    run_effect runtime use x action w (λ out _, hold x ∗ P out) -∗
    run_effect runtime (cleanup_binding use drop) x (cleanup release x action) w
      (λ out _, P out).
  Proof.
    iIntros "#Hdrop H". iApply (run_cleanup with "H").
    iIntros (out mid _) "[Hx HP] Hw". iApply (run_wand with "(Hdrop Hx Hw)").
    iIntros (_) "H". iDestruct "H" as (final Hrel) "Hw". iExists final. by iFrame.
  Qed.

  Lemma run_then_drop {A} (first : binding Σ A (api_result O E)) arg
      (action : effect W O E) (then_do : O -> effect W B E) w Q P :
    drop_value_spec runtime hold release drop -∗
    run_effect runtime first arg action w Q -∗
    (∀ e mid, ⌜action w (Raised e) mid⌝ -∗ Q (Raised e) mid -∗ P (Raised e)) -∗
    (∀ x mid, ⌜action w (Returned x) mid⌝ -∗ Q (Returned x) mid -∗ runtime mid None -∗
      run_effect runtime use x (then_do x) mid (λ out _, hold x ∗ P out)) -∗
    run_effect runtime (chain_binding first (cleanup_binding use drop)) arg
      (chain action (λ x, cleanup release x (then_do x))) w (λ out _, P out).
  Proof.
    iIntros "#Hdrop Hfirst Herr Huse". iApply (run_chain with "Hfirst Herr").
    iIntros (x mid Hstep) "HQ Hw".
    by iApply (run_and_drop with "Hdrop (Huse [//] HQ Hw)").
  Qed.
End Cleanup.
