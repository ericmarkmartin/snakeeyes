From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Audit BuildUnits.
From SnakeEyes.CAPI Require Import Forward Vararg BuildInput AuditPlan.
From SnakeEyes.Examples.AuditPlan Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition mixed := [Pointer VaList.Object; Number i32; Pointer VaList.CString; Number i64].
Definition callback := [Pointer VaList.Builder; Pointer VaList.VoidPtr].

Section Audit.
  Context {W O C E : Type} `{!refinedcG Σ}.
  Variable audit : audit_model W O C E.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation contract := (api audit m runtime receiver owned).
  Local Notation forward kinds :=
    (wp_forward_call audit m runtime receiver owned kinds "event" "fmt").

  Theorem wp_no_values client entry :
    fntbl_entry client (impl_client_no_values entry) -∗
    contract [] entry -∗ contract [] client.
  Proof. refine (forward [] [] client entry _ _); [done|check_forwarder]. Qed.

  Theorem wp_mixed client entry :
    fntbl_entry client (impl_client_mixed entry) -∗
    contract mixed entry -∗ contract mixed client.
  Proof.
    refine (forward mixed ["item";"number";"data";"size"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Theorem wp_convert client entry :
    fntbl_entry client (impl_client_convert entry) -∗
    contract callback entry -∗ contract callback client.
  Proof. refine (forward callback ["make";"arg"] client entry _ _); [done|check_forwarder]. Qed.

  Theorem wp_pair client entry :
    fntbl_entry client (impl_client_pair entry) -∗
    contract (callback ++ callback) entry -∗ contract (callback ++ callback) client.
  Proof.
    refine (forward (callback ++ callback) ["a";"arg_a";"b";"arg_b"] client entry _ _);
      [done|check_forwarder].
  Qed.
End Audit.
