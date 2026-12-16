From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods LengthConversion Loan RootedTest.

Section Consumption.
  Context {Σ : gFunctors} {W E A B C : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : B -> iProp Σ.
  Variable live : C -> iProp Σ.

  (* The incoming resource is consumed on both exits. A successful
     operation can transfer that resource directly, or return an
     independent one and retire the input. *)
  Definition consuming (action : B -> effect W C E)
      (entry : binding Σ B (api_result C E)) : iProp Σ :=
    (□ ∀ tmp w, hold tmp -∗ runtime w None -∗
      run_effect runtime entry tmp (action tmp) w (λ out _, success_refs live out))%I.

  Lemma chain_consumer first next action follow :
    loan_operation runtime input hold action first -∗ consuming follow next -∗
    loan_operation runtime input live (λ x, chain (action x) follow)
      (chain_binding first next).
  Proof.
    iIntros "#Hfirst #Hnext !>" (x w) "Hx Hw".
    iApply (run_chain runtime first next x (action x) follow w _ _ with "(Hfirst Hx Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (tmp mid _) "[Hx Htmp] Hw".
      iApply (run_effect_frame with "Hx (Hnext Htmp Hw)").
  Qed.

  Lemma consume_release action entry release drop :
    loan_operation runtime hold live action entry -∗
    drop_value_spec runtime hold release drop -∗
    consuming (λ tmp, cleanup release tmp (action tmp)) (cleanup_binding entry drop).
  Proof.
    iIntros "#Hentry #Hdrop !>" (tmp w) "Htmp Hw".
    iApply (run_cleanup runtime entry drop tmp (action tmp) release w _ _
      with "(Hentry Htmp Hw)").
    iIntros (out mid _) "[Htmp Hout] Hw".
    iApply (run_wand drop with "(Hdrop Htmp Hw)"). iIntros (u) "H".
    iDestruct "H" as (after Hd) "Hw". iExists after. by iFrame.
  Qed.

  Lemma choose_operation predicate yes no test left right :
    rooted_test runtime hold predicate test -∗
    loan_operation runtime hold live yes left -∗
    loan_operation runtime hold live no right -∗
    loan_operation runtime hold live (λ x w, if predicate w x then yes x w else no x w)
      (branch test left right).
  Proof.
    iIntros "#Htest #Hleft #Hright !>" (x w) "Hx Hw".
    iApply (run_branch runtime hold predicate test left right x w _ with "Htest Hx Hw").
    iIntros "Hx Hw". destruct (predicate w x).
    - by iApply ("Hleft" with "Hx Hw").
    - by iApply ("Hright" with "Hx Hw").
  Qed.
End Consumption.

Section Composition.
  Context {Σ : gFunctors} {W E A B C : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : B -> iProp Σ.
  Variable live : C -> iProp Σ.

  Lemma sequence_consumers first next action follow :
    consuming runtime input hold action first -∗ consuming runtime hold live follow next -∗
    consuming runtime input live (λ x, chain (action x) follow)
      (chain_binding first next).
  Proof.
    iIntros "#Hfirst #Hnext !>" (x w) "Hx Hw".
    iApply (run_chain runtime first next x (action x) follow w _ _ with "(Hfirst Hx Hw)").
    - by iIntros (e mid _) "_".
    - iIntros (tmp mid _) "Htmp Hw". by iApply ("Hnext" with "Htmp Hw").
  Qed.

End Composition.
