From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects SourceLine.
From SnakeEyes.Iris Require Import Contract Bind Effects Indicator.

Section Quiet.
  Context {Σ : gFunctors} {W A R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable release : E -> W -> W -> Prop.
  Variable reset : binding Σ unit unit.
  Variable attempt : binding Σ A (api_result R E).

  Definition value (out : api_result R E) :=
    match out with Returned r => Some r | Raised _ => None end.

  Definition suppress :=
    dispatch (λ a, invoke attempt a (λ out,
      match out with
      | Returned r => finish (Some r)
      | Raised _ => invoke reset tt (λ _, finish None)
      end)).

  (* Failed attempts are cleared immediately. The next operation
     gets the world produced by destruction of the failed result. *)
  Theorem run_quiet a action w (Q : option R -> iProp Σ) :
    clear_spec runtime release reset -∗
    run_effect runtime attempt a action w (λ out _, Q (value out)) -∗
    run suppress a (λ seen, ∃ after, ⌜quiet release action w seen after⌝ ∗ Q seen ∗ runtime after None).
  Proof.
    iIntros "#Hclear H". iApply (run_wand attempt with "H").
    iIntros ([r|e]) "H"; iDestruct "H" as (mid Hrun) "[HQ Hw]".
    - iExists mid. by iFrame.
    - iApply (run_wand with "(Hclear Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hclear) "Hw". iExists after. iFrame.
      iPureIntro. by exists e, mid.
  Qed.
End Quiet.
