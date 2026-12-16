From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError DirectImport.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan ResultLoan
  LengthConversion OnError ReleaseAll ReleaseRealization Realization RealizeEffects.

Section Transfer.
  Context {Σ : gFunctors} {W A B E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable output : A -> B -> iProp Σ.

  (* Each successful result can carry resources indexed by the original
     input. An exception transfers none. The operation needs to arrange
     cleanup explicitly before handing back the pending indicator. *)
  Definition success_loan (action : A -> effect W B E)
      (entry : binding Σ A (api_result B E)) :=
    (□ ∀ a w, input a -∗ runtime w None -∗
      run_effect runtime entry a (action a) w
        (λ out _, success_refs (output a) out))%I.

End Transfer.

Section Composition.
  Context {Σ : gFunctors} {W A B C E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable output : A -> B -> iProp Σ.

  Lemma chain_success first second (finish : A -> C -> iProp Σ) call next :
    success_loan runtime input output first call -∗
    success_loan runtime (λ ab, output ab.1 ab.2) (λ ab, finish ab.1)
      (λ ab, second ab.1 ab.2) next -∗
    success_loan runtime input finish (λ a, chain (first a) (second a)) (result_entry call next).
  Proof.
    iIntros "#Hfirst #Hnext !>" (a w) "Ha Hw".
    iApply (run_chain runtime call (reindex_binding next (pair a)) a (first a) (second a)
      w _ _ with "(Hfirst Ha Hw)").
    - by iIntros (e mid _) "_".
    - iIntros (v mid _) "Hmid Hw". by iApply ("Hnext" $! (a,v) mid with "Hmid Hw").
  Qed.
End Composition.

Section Guards.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable drop : binding Σ O unit.

  Lemma guard_loan {A} (live : A -> iProp Σ) action entry :
    loan_operation runtime hold live action entry -∗
    drop_value_spec runtime hold release drop -∗
    success_loan runtime hold (λ x y, hold x ∗ live y)%I
      (λ x, on_error release x (action x)) (on_error_binding entry drop).
  Proof.
    iIntros "#Hcall #Hdrop !>" (x w) "Hx Hw".
    iPoseProof (run_on_error runtime hold release entry drop x (action x) w
      (success_refs live) with "Hdrop (Hcall Hx Hw)") as "H".
    iApply (run_effect_wand with "H"). by iIntros ([r|e] after _) "H".
  Qed.

  Definition pair_drop :=
    reindex_binding (drain_binding drop) (λ a : O * O, [a.1;a.2]).

  Lemma implement_pair_drop :
    drop_value_spec runtime hold release drop -∗
    drop_value_spec runtime (together hold hold) (drop_pair release) pair_drop.
  Proof.
    iIntros "#Hdrop !>" ([x y] err w) "[Hx Hy] Hw".
    iApply (run_release_all runtime hold release drop [x;y] err w with "Hdrop [Hx Hy] Hw").
    by iFrame.
  Qed.

  Lemma realize_pair_drop : realizable drop -> realizable pair_drop.
  Proof. intros Hdrop. apply realize_reindex, realize_drain, Hdrop. Qed.
End Guards.
