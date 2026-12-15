From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorPhase.
From SnakeEyes.Iris Require Import Contract Effects Methods.

Section Bindings.
  Context {Σ : gFunctors} {A O S E : Type}.
  Variable slots : S -> binding Σ A (api_result (option O) E).
  Variable otherwise : binding Σ A (api_result O E).

  Fixpoint run_handlers (choices : list S) (arg : A) (Φ : api_result O E -> iProp Σ) :=
    match choices with
    | [] => run otherwise arg Φ
    | s :: rest => run (slots s) arg (λ out, match out with
        | Raised e => Φ (Raised e)
        | Returned (Some v) => Φ (Returned v)
        | Returned None => run_handlers rest arg Φ
        end)
    end.

  Definition phase_binding (choices : list S) : binding Σ A (api_result O E).
  Proof.
    refine {| run := run_handlers choices |}.
    intros arg Φ Ψ. induction choices as [|s rest IH]; iIntros "H Hk".
    - by iApply (run_wand otherwise with "H Hk").
    - iApply (run_wand (slots s) with "H"). iIntros ([[v|]|e]) "H".
      + by iApply "Hk".
      + iApply (IH with "H Hk").
      + by iApply "Hk".
  Defined.
End Bindings.

Section Phase.
  Context {Σ : gFunctors} {W A O S E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable loan : iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable invoke : S -> effect W (option O) E.
  Variable fallback : effect W O E.
  Variable slots : S -> binding Σ A (api_result (option O) E).
  Variable otherwise : binding Σ A (api_result O E).
  Variable arg : A.

  Definition accepted_ref (value : option O) : iProp Σ :=
    match value with Some v => hold v | None => emp end%I.

  Definition handlers_spec (choices : list S) : iProp Σ :=
    (□ ∀ s w, ⌜s ∈ choices⌝ -∗ loan -∗ runtime w None -∗
      run_effect runtime (slots s) arg (invoke s) w
        (λ out _, loan ∗ success_refs accepted_ref out))%I.

  Definition otherwise_spec : iProp Σ :=
    (□ ∀ w, loan -∗ runtime w None -∗
      run_effect runtime otherwise arg fallback w (λ out _, loan ∗ success_refs hold out))%I.

  (* A decline carries forward the actual post-call world and every
     input loan, after consuming the owned NotImplemented. An accepted
     result transfers one owned value and stops the search. *)
  Lemma run_operator_phase choices w :
    handlers_spec choices -∗ otherwise_spec -∗ loan -∗ runtime w None -∗
    run_effect runtime (phase_binding slots otherwise choices) arg
      (λ first, phase invoke choices first fallback) w
      (λ out _, loan ∗ success_refs hold out)%I.
  Proof.
    revert w. induction choices as [|s rest IH]; iIntros (w) "#Hslots #Hother Harg Hw".
    - iApply (run_wand otherwise with "(Hother Harg Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hcall) "[Hout Hw]". iExists after. iFrame.
      iPureIntro. by apply phase_empty.
    - iApply (run_wand (slots s) with "(Hslots [] Harg Hw)").
      { iPureIntro. by left. }
      iIntros (out) "H". iDestruct "H" as (mid Hcall) "([Harg Hresult] & Hw)".
      destruct out as [[v|]|e].
      + iExists mid. iFrame. iPureIntro. apply PhaseValue, Accepted. done.
      + iPoseProof (IH mid with "[] Hother Harg Hw") as "Hnext".
        { iIntros "!>" (t next Ht) "Harg Hw". iApply ("Hslots" with "[] Harg Hw").
          iPureIntro. by right. }
        iApply (run_wand (phase_binding slots otherwise rest) with "Hnext").
        iIntros (out) "H". iDestruct "H" as (after Htail) "[Hout Hw]".
        iExists after. iFrame. iPureIntro. apply phase_step. right. right. by exists mid.
      + iExists mid. iFrame. iPureIntro. apply PhaseError, Failed. done.
  Qed.
End Phase.
