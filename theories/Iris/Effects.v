From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.

(* Compose bindings directly. The continuation of a successful call
   receives its value. A failed call bypasses that continuation. *)
Section Bindings.
  Context {Σ : gFunctors} {Arg A B E : Type}.

  Definition pure_binding (value : Arg -> A) : binding Σ Arg (api_result A E).
  Proof.
    refine {| run := λ x Φ, Φ (Returned (value x)) |}.
    iIntros (x Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Definition chain_binding (first : binding Σ Arg (api_result A E))
      (next : binding Σ A (api_result B E)) : binding Σ Arg (api_result B E).
  Proof.
    refine {| run := λ x Φ, run first x (λ out,
      match out with Returned a => run next a Φ | Raised e => Φ (Raised e) end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (out) "H". destruct out as [a|e].
    - iApply (run_wand with "H Hk").
    - by iApply "Hk".
  Defined.

  (* Drop a temporary on both exits. The result of the call survives
     the release, which can itself execute code. *)
  Definition cleanup_binding (call : binding Σ Arg (api_result A E))
      (drop : binding Σ Arg unit) : binding Σ Arg (api_result A E).
  Proof.
    refine {| run := λ x Φ, run call x (λ out, run drop x (λ _, Φ out)) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (out) "H". iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
  Defined.
End Bindings.

Section Effects.
  Context {Σ : gFunctors} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Context {Arg A B : Type}.
  Implicit Types (first : binding Σ Arg (api_result A E)) (next : binding Σ A (api_result B E)).
  Implicit Types (action : effect W A E) (then_do : A -> effect W B E).
  Implicit Types (Q : api_result A E -> W -> iProp Σ) (P : api_result B E -> W -> iProp Σ).

  Definition run_effect {X Y : Type} (first : binding Σ X (api_result Y E))
      (arg : X) (action : effect W Y E) w (Q : api_result Y E -> W -> iProp Σ) : iProp Σ :=
    run first arg (λ out, ∃ after, ⌜action w out after⌝ ∗
      Q out after ∗ runtime after (pending out))%I.

  Lemma run_succeed (value : Arg -> A) arg w Q :
    runtime w None -∗ Q (Returned (value arg)) w -∗
    run_effect (pure_binding value) arg (succeed (value arg)) w Q.
  Proof.
    iIntros "Hw HQ". iExists w. iFrame. by iPureIntro.
  Qed.

  Lemma run_effect_wand first arg action w Q Q' :
    run_effect first arg action w Q -∗
    (∀ out after, ⌜action w out after⌝ -∗ Q out after -∗ Q' out after) -∗
    run_effect first arg action w Q'.
  Proof.
    iIntros "H Hk". iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[HQ Hw]". iExists after. iFrame.
    iSplit; first done. by iApply "Hk".
  Qed.

  Lemma run_effect_frame first arg action w Q (R : iProp Σ) :
    R -∗ run_effect first arg action w Q -∗
    run_effect first arg action w (λ out after, R ∗ Q out after)%I.
  Proof.
    iIntros "HR H". iApply (run_effect_wand with "H").
    iIntros (out after _) "HQ". by iFrame.
  Qed.

  Lemma run_chain first next arg action then_do w Q P :
    run_effect first arg action w Q -∗
    (∀ e after, ⌜action w (Raised e) after⌝ -∗ Q (Raised e) after -∗ P (Raised e) after) -∗
    (∀ a mid, ⌜action w (Returned a) mid⌝ -∗ Q (Returned a) mid -∗ runtime mid None -∗
       run_effect next a (then_do a) mid P) -∗
    run_effect (chain_binding first next) arg (chain action then_do) w P.
  Proof.
    iIntros "H Herror Hnext". iApply (run_wand first with "H").
    iIntros (out) "H". iDestruct "H" as (mid Hstep) "[HQ Hw]".
    destruct out as [a|e].
    - iApply (run_wand next with "(Hnext [//] HQ Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hthen) "[HP Hw]".
      iExists after. iFrame. iPureIntro. by exists (Returned a), mid.
    - iExists mid. iFrame "Hw". iSplit.
      + iPureIntro. exists (Raised e), mid. done.
      + by iApply "Herror".
  Qed.

  Lemma run_cleanup first (drop : binding Σ Arg unit) arg action
      (release : Arg -> option E -> W -> W -> Prop) w Q Q' :
    run_effect first arg action w Q -∗
    (∀ out mid, ⌜action w out mid⌝ -∗ Q out mid -∗ runtime mid (pending out) -∗
       run drop arg (λ _, ∃ after, ⌜release arg (pending out) mid after⌝ ∗
         Q' out after ∗ runtime after (pending out))) -∗
    run_effect (cleanup_binding first drop) arg (cleanup release arg action) w Q'.
  Proof.
    iIntros "H Hdrop". iApply (run_wand first with "H").
    iIntros (out) "H". iDestruct "H" as (mid Hstep) "[HQ Hw]".
    iApply (run_wand drop with "(Hdrop [//] HQ Hw)").
    iIntros (u) "H". iDestruct "H" as (after Hrelease) "[HQ Hw]".
    iExists after. iFrame. iPureIntro. by exists mid.
  Qed.
End Effects.
