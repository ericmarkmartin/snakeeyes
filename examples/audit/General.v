From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TuplePack BuildValue BuildUnits Audit.
From SnakeEyes.CAPI Require Import Vararg Audit AuditPlan AuditCompat.
From SnakeEyes.Examples.Audit Require Import Code Proof.
Require SnakeEyes.CAPI.VaList.

Section Clients.
  Context `{!refinedcG Σ} {W O C E : Type}.
  Variable audit : audit_model W O C E.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Theorem wp_object_from_plan client entry :
    fntbl_entry client (impl_client_object entry) -∗
    api audit m runtime receiver owned [Pointer VaList.Object] entry -∗
    single_api audit runtime receiver (TuplePack.pack (tuples (objects m)))
      (null_error (objects m)) client.
  Proof.
    iIntros "Hfn Hapi".
    iApply (wp_object with "Hfn").
    by iApply (single_from_plan audit m runtime receiver owned with "Hapi").
  Qed.
End Clients.
