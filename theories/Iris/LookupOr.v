From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects HookReload.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods OperatorPhase Loan
  ScalarLoan Realization RealizeEffects RealizeHint.

Section Lookup.
  Context {Σ : gFunctors} {W A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : A -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable lookup : binding Σ A (api_result (option O) E).
  Variable fallback : binding Σ unit (api_result O E).

  (* Forward a hit without taking a new reference. Only the successful
     empty answer permits a second lookup. *)
  Definition choose := optional_binding (pure_binding id) fallback.
  Definition entry := chain_binding lookup choose.

  Theorem implement_lookup_or action load :
    loan_operation runtime borrow (accepted_ref hold) action lookup -∗
    loan_operation runtime scalar hold (λ _,load) fallback -∗
    loan_operation runtime borrow hold (λ a,lookup_or (action a) load) entry.
  Proof.
    iIntros "#Hread #Hload !>" (a w) "Ha Hw".
    iApply (run_chain runtime lookup choose a (action a)
      (λ hit, match hit with Some x => succeed x | None => load end)
      w _ _ with "(Hread Ha Hw)").
    - by iIntros (e t _) "[$ _]".
    - iIntros ([x|] t _) "[Ha Hhit] Hw".
      + iExists t. by iFrame.
      + iPoseProof ("Hload" $! tt t with "[] Hw") as "H"; first done.
        iApply (run_wand fallback with "H"). iIntros (out) "H".
        iDestruct "H" as (u Hstep) "[[_ Hr] Hw]". iExists u. by iFrame.
  Qed.

  Lemma realize_lookup_or : realizable lookup -> realizable fallback -> realizable entry.
  Proof.
    intros Hread Hload. apply realize_chain; first done.
    apply realize_optional_binding; [apply realize_pure|done].
  Qed.
End Lookup.
