From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction CancelBuild.
From SnakeEyes.Iris Require Import Contract Construction.

Local Open Scope Z_scope.

Section Cancel.
  Context {Σ : gFunctors} {W O E H V I : Type}.
  Variable model : construction_model W O E.
  Variable reclaim : array_kind -> O -> Z -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable building : array_kind -> H -> O -> list (option O) -> iProp Σ.

  (* A private builder owns its reference before publication. Its
     release may run with a pending exception, including during
     cleanup of a different failed operation. *)
  Definition discard_vacant kind (drop : binding Σ H unit) :=
    (□ ∀ p x n w err, ⌜0 ≤ n⌝ -∗ building kind p x (vacant n) -∗ runtime w err -∗
      run drop p (λ _, ∃ after, ⌜reclaim kind x n w after⌝ ∗ runtime after err))%I.

  Definition cancel_post kind n w out :=
    (∃ after, ⌜cancel_build model reclaim kind n w out after⌝ ∗
      runtime after (pending_error out))%I.

  Lemma run_cancel_build kind make drop i n w :
    index i n ->
    create_spec model runtime index denotes test building kind make -∗
    discard_vacant kind drop -∗ runtime w None -∗
    run make i (λ v,
      (⌜denotes v None⌝ ∗ ∃ e, cancel_post kind n w (Raised e)) ∨
      ∃ p, ⌜denotes v (Some p)⌝ ∗ test p ∗
        run drop p (λ _, cancel_post kind n w (Returned tt)))%I.
  Proof.
    iIntros (Hi) "#Hmake #Hdrop Hw".
    iPoseProof ("Hmake" $! i n w with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "H".
    iDestruct "H" as ([x|e] mid Hcreate) "[Hcreated Hw]".
    - iDestruct "Hcreated" as (p Hv) "[Ht Hb]".
      have Hn : 0 ≤ n by inversion Hcreate.
      iRight. iExists p. iFrame "Ht". iSplit; first done.
      iPoseProof ("Hdrop" $! p x n mid None with "[//] Hb Hw") as "H".
      iApply (run_wand with "H"). iIntros (u) "(%after & %Hreclaim & Hw)".
      iExists after. iFrame "Hw". iPureIntro. by exists (Returned x), mid.
    - iLeft. iFrame "Hcreated". iExists e, mid. iFrame "Hw".
      iPureIntro. by apply cancel_failure.
  Qed.
End Cancel.
