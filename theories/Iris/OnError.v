From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError.
From SnakeEyes.Iris Require Import Contract Effects Methods LengthConversion Realization.

(* Keep the argument on success. A failing operation must return the
   argument reference so that the caller can release it with the pending
   exception intact. Only resources independent of the intermediate
   world are carried past a potentially reentrant release. *)
Section OnError.
  Context {Σ : gFunctors} {W O A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Local Notation result := (api_result A E).
  Variable action : binding Σ O result.
  Variable drop : binding Σ O unit.

  Definition on_error_binding : binding Σ O result.
  Proof.
    refine {| run := λ obj Φ, run action obj (λ r, match r with
      | Returned a => Φ (Returned a)
      | Raised e => run drop obj (λ _, Φ (Raised e))
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand action with "H"). iIntros ([a|e]) "H".
    - by iApply "Hk".
    - iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma run_on_error obj step w (Q : result -> iProp Σ) :
    drop_value_spec runtime hold release drop -∗
    run_effect runtime action obj step w (λ out _, hold obj ∗ Q out) -∗
    run_effect runtime on_error_binding obj (on_error release obj step) w
      (λ out _, success_refs (λ _, hold obj) out ∗ Q out).
  Proof.
    iIntros "#Hdrop H". iApply (run_wand action with "H").
    iIntros ([v|e]) "H"; iDestruct "H" as (mid Hstep) "([Hx HQ] & Hw)".
    - iExists mid. by iFrame.
    - iApply (run_wand drop with "(Hdrop Hx Hw)"). iIntros (_) "H".
      iDestruct "H" as (last Hdrop) "Hw". iExists last. iFrame.
      iPureIntro. by exists mid.
  Qed.

  Lemma realize_on_error :
    realizable action -> realizable drop -> realizable on_error_binding.
  Proof.
    iIntros (Haction Hdrop obj Φ) "H".
    iMod (Haction obj _ with "H") as ([v|e]) "H".
    - by iExists (Returned v).
    - iMod (Hdrop obj _ with "H") as (_) "H". by iExists (Raised e).
  Qed.
End OnError.
