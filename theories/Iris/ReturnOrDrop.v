From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ReturnOrDrop.
From SnakeEyes.Iris Require Import Contract Effects Loan ScalarLoan LengthConversion
  ResultLoan Realization.

Section Result.
  Context {Σ : gFunctors} {W A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : A -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable action : A -> O -> effect W unit E.
  Variable call : binding Σ (A * O) (api_result unit E).
  Variable drop : binding Σ O unit.

  Definition return_binding : binding Σ (A * O) (api_result O E).
  Proof.
    refine {| run := λ pair Φ, run call pair (λ status, match status with
      | Returned _ => Φ (Returned pair.2)
      | Raised e => run drop pair.2 (λ _, Φ (Raised e))
      end) |}.
    iIntros (pair Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([[]|e]) "H"; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  (* Access to the argument is a separate loan. Only the extra
     occurrence obtained from the first operation can be transferred
     or consumed. *)
  Lemma implement_return :
    loan_operation runtime (together borrow hold) scalar (λ a, action a.1 a.2) call -∗
    drop_value_spec runtime hold release drop -∗
    result_service runtime borrow hold hold
      (λ a obj, return_or_drop release obj (action a obj)) return_binding.
  Proof.
    iIntros "#Hcall #Hdrop !>" (a obj w) "Ha Hobj Hw".
    iPoseProof ("Hcall" $! (a,obj) w with "[Ha Hobj] Hw") as "H"; first by iFrame.
    iApply (run_wand call with "H"). iIntros (status) "H".
    iDestruct "H" as (mid Hrun) "[[[Ha Hobj] _] Hw]".
    destruct status as [[]|e].
    - iExists mid. iFrame. iPureIntro. by apply returned.
    - iApply (run_wand drop with "(Hdrop Hobj Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hd) "Hw". iExists after. iFrame.
      iPureIntro. apply rejected. by exists mid.
  Qed.

  Lemma realize_return :
    realizable call -> realizable drop -> realizable return_binding.
  Proof.
    iIntros (Hcall Hdrop pair Φ) "H".
    iMod (Hcall pair _ with "H") as ([[]|e]) "H".
    - by iExists (Returned pair.2).
    - iMod (Hdrop pair.2 _ with "H") as (_) "H". by iExists (Raised e).
  Qed.
End Result.
