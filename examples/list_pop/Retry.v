From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Forward Indexed Unary Exception Reference.
From SnakeEyes.Palladium Require Import RetryOnce.
From SnakeEyes.Examples.ListPop Require Import Code.

From SnakeEyes.CAPI Require Import Retry.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition pop_params := [("receiver",PtrOp);("index",IntOp ssize_t)].

Lemma retry_body clear pop :
  retries pop_params "item" (impl_client_retry_pop clear pop) clear pop.
Proof. unfold pop_params. check_retry. Qed.

Section Body.
  Context `{!refinedcG Σ}.
  Variable clear pop p : loc.
  Variable iv : val.
  Variable Φ : val -> iProp Σ.

  Definition retry_steps := Retry.retry_steps clear pop [val_of_loc p; iv] Φ.

  Lemma wp_retry_steps client n :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_pop clear pop) -∗
    WP call_index pop p iv {{ retry_steps }} -∗ WP call_index client p iv {{ Φ }}.
  Proof.
    intros Hi. refine (Retry.wp_retry_steps clear pop [val_of_loc p; iv] Φ
      pop_params "item" _ client (retry_body clear pop) _).
    check_arguments.
  Qed.
End Body.

Section Recovery.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable attempt : effect W O E.
  Variable dismiss : E -> W -> W -> Prop.
  Variable pop p : loc.
  Variable iv : val.
  Variable w : W.
  Variable R : iProp Σ.

  Definition attempts :=
    Retry.attempts runtime owned attempt dismiss pop [val_of_loc p; iv] w R.

  Lemma wp_retry_at client clear n :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_pop clear pop) -∗ attempts -∗
    clear_spec runtime dismiss clear -∗ owned_test owned wp_if_precond -∗ R -∗ runtime w None -∗
    WP call_index client p iv {{ v, R ∗ object_post runtime owned (retry_once attempt dismiss w) v }}.
  Proof.
    intros Hi. refine (Retry.wp_retry_at runtime owned attempt dismiss pop [val_of_loc p; iv]
      w R pop_params "item" _ client clear (retry_body clear pop) _).
    check_arguments.
  Qed.
End Recovery.
