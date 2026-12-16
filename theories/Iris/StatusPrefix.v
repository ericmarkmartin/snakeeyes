From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects StatusPrefix.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan ScalarLoan LoanFrame
  Realization RealizeEffects.

Section Prefix.
  Context {Σ : gFunctors} {W H A B E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable check : effect W unit E.
  Variable body : A -> effect W B E.
  Variable first : binding Σ unit (api_result unit E).
  Variable next : binding Σ H (api_result B E).

  (* The original handle is neither inspected nor consumed by [first]. *)
  Definition entry := dependent_binding (λ h : H,
    chain_binding (reindex_binding first (λ _ : H,tt))
      (reindex_binding next (λ _ : unit,h))).

  Lemma realize_prefix :
    realizable first -> realizable next -> realizable entry.
  Proof.
    intros Hf Hn h Φ.
    exact (realize_chain _ _ Hf (realize_reindex _ (λ _ : unit,h) Hn) tt Φ).
  Qed.

  Variable receive : H -> A -> iProp Σ.

  Lemma reserve_unary extra :
    unary_spec runtime receive body next -∗
    unary_spec (reserved extra runtime) receive body next.
  Proof.
    iIntros "#Hnext !>" (h a w) "Ha [Hr Hw]".
    iApply (run_wand next with "(Hnext Ha Hw)"). iIntros (out) "H".
    iDestruct "H" as (t Hstep) "[Ha Hw]". iExists t. by iFrame.
  Qed.

  Theorem unary_prefix :
    loan_operation runtime scalar scalar (λ _,check) first -∗
    unary_spec runtime receive body next -∗
    unary_spec runtime receive (before check body) entry.
  Proof.
    iIntros "#Hfirst #Hnext !>" (h a w) "Ha Hw".
    iPoseProof ("Hfirst" $! tt w with "[] Hw") as "H"; first done.
    iApply (run_wand first with "H"). iIntros (out) "H".
    iDestruct "H" as (u Hcheck) "[_ Hw]". destruct out as [[]|e].
    - iApply (run_wand next with "(Hnext Ha Hw)"). iIntros (r) "H".
      iDestruct "H" as (t Hcall) "[Ha Hw]". iExists t. iFrame.
      iPureIntro. by exists (Returned tt),u.
    - iExists u. iFrame. iPureIntro. by exists (Raised e),u.
  Qed.
End Prefix.

Section Loans.
  Context {Σ : gFunctors} {W A B E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable output : B -> iProp Σ.
  Variable check : effect W unit E.
  Variable body : A -> effect W B E.
  Variable first : binding Σ unit (api_result unit E).
  Variable next : binding Σ A (api_result B E).

  Theorem loan_prefix :
    loan_operation runtime scalar scalar (λ _,check) first -∗
    loan_operation runtime input output body next -∗
    loan_operation runtime input output (before check body) (entry first next).
  Proof.
    iIntros "#Hfirst #Hnext !>" (a w) "Ha Hw".
    iPoseProof ("Hfirst" $! tt w with "[] Hw") as "H"; first done.
    iApply (run_chain runtime first (reindex_binding next (λ _ : unit,a))
      tt check (λ _,body a) w _ _ with "[Ha H]").
    - iApply (run_effect_frame with "Ha H").
    - by iIntros (e t _) "[$ _]".
    - iIntros ([] t _) "[Ha _] Hw". by iApply ("Hnext" $! a t with "Ha Hw").
  Qed.
End Loans.
