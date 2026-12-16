From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text DecimalChars DecimalSurface.
From SnakeEyes.Iris Require Import Contract Effects Argument RootedOperation
  Loan StorageRead Realization RealizeEffects.

Section Selection.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation call := (binding Σ O result).
  Local Notation operation := (rooted_operation runtime hold).

  Variable make : O -> text -> effect W O E.
  Variable retain : call.
  Variable allocate : binding Σ (O * text) result.

  Definition ascii_spec :=
    loan_operation runtime (λ a, hold a.1) hold (λ a, make a.1 a.2) allocate.

  Definition prepared_entry (ascii : bool) s :=
    if ascii then retain else reindex_binding allocate (λ x, (x,transform s)).

  Lemma implement_ascii ascii s :
    operation succeed retain -∗ ascii_spec -∗
    operation (λ x, prepare_ascii make x ascii s) (prepared_entry ascii s).
  Proof.
    iIntros "#Hretain #Hmake !>" (x w) "Hx Hw". destruct ascii.
    - by iApply ("Hretain" with "Hx Hw").
    - by iApply ("Hmake" $! (x,transform s) with "Hx Hw").
  Qed.

  Lemma realize_prepared ascii s :
    realizable retain -> realizable allocate -> realizable (prepared_entry ascii s).
  Proof. intros Hr Ha. destruct ascii; first done. by apply realize_reindex. Qed.

  Variable view : W -> O -> surface.
  Variable worker : surface -> call.
  Local Notation project := (λ w x, Some (view w x)).

  (* Read the current input once before a preparation or buffer
     callback can mutate the receiver. *)
  Definition dispatch_entry : call.
  Proof.
    refine {| run := λ x Φ, run (storage_read runtime project) x
      (λ k, run (worker k) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (k) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_dispatch (action : O -> surface -> effect W O E) :
    (∀ k, operation (λ x, action x k) (worker k)) -∗
    operation (λ x w, action x (view w x) w) dispatch_entry.
  Proof.
    iIntros "#Hworker !>" (x w) "Hx Hw".
    iApply (run_storage_read runtime project w None x (view w x) _ eq_refl with "Hw").
    iIntros "Hw". by iApply ("Hworker" $! (view w x) with "Hx Hw").
  Qed.

  Lemma realize_dispatch :
    (forall k, realizable (worker k)) -> realizable dispatch_entry.
  Proof.
    iIntros (Hr x Φ) "H".
    iMod (realize_storage_read runtime project x _ with "H") as (k) "H".
    by iApply (Hr k).
  Qed.
End Selection.
