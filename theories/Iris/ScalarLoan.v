From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Publication StorageRead
  Realization.

Definition scalar {Σ A} (_ : A) : iProp Σ := emp%I.

Section Scalars.
  Context {Σ : gFunctors} {W E A B : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable keep : A -> iProp Σ.

  (* No result root is required for an unboxed answer. This makes a
     scalar-returning API usable as a stage in an object operation. *)
  Lemma scalar_equiv (action : A -> effect W B E) (entry : binding Σ A (api_result B E)) :
    unary_spec runtime (logical_handle keep) action entry ⊣⊢
      loan_operation runtime keep scalar action entry.
  Proof.
    iSplit.
    - iIntros "#H !>" (a w) "Ha Hw".
      iApply (run_unary runtime (logical_handle keep) action entry a a w
        with "H [Ha] Hw"); first by iFrame.
      iIntros (out after Hstep) "[_ Ha] Hw".
      iExists after. iFrame. by destruct out.
    - iIntros "#H !>" (h a w) "[-> Ha] Hw".
      iApply (run_wand entry with "(H Ha Hw)"). iIntros (out) "Hr".
      iDestruct "Hr" as (after Hstep) "[[Ha _] Hw]". iExists after. by iFrame.
  Qed.

  Variable project : W -> A -> option B.
  Definition read_scalar : binding Σ A (api_result B E) :=
    storage_read runtime (λ w a, option_map Returned (project w a)).

  Lemma realize_scalar : realizable read_scalar.
  Proof. apply realize_storage_read. Qed.

  Lemma run_scalar w a value Φ :
    project w a = Some value -> runtime w None -∗
    (runtime w None -∗ Φ (Returned value)) -∗ run read_scalar a Φ.
  Proof.
    iIntros (Hp) "Hw Hk".
    iApply (run_storage_read runtime (λ u x, option_map Returned (project u x)) w None a
      (Returned value) with "Hw Hk"). by rewrite Hp.
  Qed.
End Scalars.
