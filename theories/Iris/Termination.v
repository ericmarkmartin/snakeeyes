From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Embedding Termination.
From SnakeEyes.Iris Require Import Contract Embedding SequenceCalls.

Section Terminal.
  Context {Σ : gFunctors} {W T I F P : Type}.
  Variable m : embedding W T I F.
  Variable ops : process_ops Σ W T I.

  (* The postcondition belongs to the host receiving the request.
     It is never returned to a caller in the terminating process. *)
  Definition exit_post requested s w event :=
    (∃ next after, ⌜exit_transition m requested s w event next after⌝ ∗
      process m ops next after)%I.

  Definition exit_spec {A : Type} (integer : A -> Z -> Prop) (entry : binding Σ A terminal) : iProp Σ :=
    (□ ∀ a requested s w, ⌜integer a requested⌝ -∗ process m ops s w -∗
      run entry a (exit_post requested s w))%I.

  Definition host_exit (emit : binding Σ Z terminal) :=
    (□ ∀ n, run emit n (λ event, ⌜event = RequestExit n⌝))%I.

  Definition orderly (finish : binding Σ unit bool) (emit : binding Σ Z terminal) :=
    sequence_calls finish emit (λ _ : Z, tt) exit_code.

  Lemma implement_exit finish emit :
    finish_spec m ops finish -∗ host_exit emit -∗
    exit_spec (@eq Z) (orderly finish emit).
  Proof.
    iIntros "#Hfinish #Hemit !>" (a requested s w ->) "Hprocess".
    rewrite /orderly /sequence_calls /=.
    iApply (run_wand with "(Hfinish Hprocess)").
    iIntros (failed) "H". iDestruct "H" as (next after Hfinish) "Hprocess".
    iPoseProof ("Hemit" $! (exit_code requested failed)) as "H".
    iApply (run_wand with "H"). iIntros (event ->).
    iExists next, after. iFrame. iPureIntro. by exists failed.
  Qed.

  Variable input : P -> text -> iProp Σ.
  Variable emergency : text -> iProp Σ.

  (* Diagnostic reporting may read host resources and invoke callbacks.
     No orderly interpreter teardown or resource return is promised. *)
  Definition fatal_spec (entry : binding Σ P terminal) : iProp Σ :=
    (□ ∀ p message, input p message -∗ emergency message -∗
      run entry p (λ event, ⌜event = RequestAbort message⌝))%I.
End Terminal.
