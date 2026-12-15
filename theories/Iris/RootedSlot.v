From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dispatch.
From SnakeEyes.Iris Require Import Contract Effects Methods ObjectCall Publication Loan PreparedSlot.

(* The selected handler must return a separate root on success. Its
   domain can be restricted to the objects and worlds that reach it. *)
Section Rooted.
  Context {Σ : gFunctors} {W A S O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : A -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable lookup : W -> A -> option S.
  Variable missing : A -> W -> E -> W -> Prop.
  Variable invoke : S -> A -> effect W O E.
  Local Notation result := (api_result O E).
  Local Notation operation := (binding Σ A result).

  Definition selected_loan (choice : option S) (action : A -> effect W O E)
      (entry : operation) : iProp Σ :=
    (□ ∀ a w, ⌜lookup w a = choice⌝ -∗ borrow a -∗ runtime w None -∗
      run_effect runtime entry a (action a) w (λ out _, borrow a ∗ success_refs hold out))%I.

  Lemma restrict_loan choice action entry :
    loan_operation runtime borrow hold action entry -∗ selected_loan choice action entry.
  Proof.
    iIntros "#H !>" (a w _) "Ha Hw". by iApply ("H" with "Ha Hw").
  Qed.

  Lemma dispatch_loan read handlers fallback :
    slot_read_spec runtime (logical_handle borrow) lookup read -∗
    (□ ∀ s, selected_loan (Some s) (invoke s) (handlers s)) -∗
    selected_loan None (λ a, reject (missing a)) fallback -∗
    loan_operation runtime borrow hold (slot_call lookup missing invoke)
      (slot_binding read handlers fallback).
  Proof.
    iIntros "#Hread #Hhandlers #Hfallback !>" (a w) "Ha Hw".
    iApply (run_wand read with "(Hread [Ha] Hw)"); first by iFrame.
    iIntros (choice) "(-> & [_ Ha] & Hw)".
    destruct (lookup w a) as [s|] eqn:Hslot.
    - iApply (run_wand with "(Hhandlers [//] Ha Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
      iPureIntro. by apply (Dispatch _ _ _ _ _ s).
    - iApply (run_wand with "(Hfallback [//] Ha Hw)"). iIntros (out) "H".
      iDestruct "H" as (after (e & -> & Hmissing)) "[Hrefs Hw]". iExists after. iFrame.
      iPureIntro. by apply Missing.
  Qed.

  Lemma publish_slot {P V H} (argument : P -> A -> iProp Σ)
      resolve denotes (owns : H -> O -> iProp Σ) (publish : binding Σ result V)
      read handlers fallback :
    loan_spec runtime argument borrow resolve -∗ publication_spec runtime hold denotes owns publish -∗
    slot_read_spec runtime (logical_handle borrow) lookup read -∗
    (□ ∀ s, selected_loan (Some s) (invoke s) (handlers s)) -∗
    selected_loan None (λ a, reject (missing a)) fallback -∗
    unary_spec runtime argument (slot_call lookup missing invoke)
      (owned_binding denotes owns
        (loan_binding resolve (publish_binding (slot_binding read handlers fallback) publish))).
  Proof.
    iIntros "Hloan Hpub Hr Hsteps Hmiss".
    iApply (publish_loan with "Hloan Hpub").
    by iApply (dispatch_loan with "Hr Hsteps Hmiss").
  Qed.
End Rooted.
