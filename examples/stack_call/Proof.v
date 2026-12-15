From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StackPlan.
From SnakeEyes.CAPI Require Import Forward Vararg BuildInput VariadicCalls StackCall.
From SnakeEyes.Examples.StackCall Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition mixed := [Pointer VaList.Object;Number i32;Pointer VaList.CString;Number i64].
Definition six := replicate 6 (Pointer VaList.Object).
Definition steps := [Pointer VaList.Builder;Pointer VaList.VoidPtr;Pointer VaList.Builder;Pointer VaList.VoidPtr;
                     Pointer VaList.Builder;Pointer VaList.VoidPtr;Pointer VaList.Builder;Pointer VaList.VoidPtr].
Definition mixed_names : list var_name := ["item";"number";"data";"size"].
Definition step_names : list var_name := ["a";"arg_a";"b";"arg_b";"c";"arg_c";"d";"arg_d"].

Section Clients.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation function := (function_api m runtime receiver owned).
  Local Notation method := (method_api m runtime receiver owned).
  Local Notation direct kinds :=
    (wp_forward_call m runtime receiver owned function_args unnamed kinds
      [("target",PtrOp)] "fmt").
  Local Notation named kinds :=
    (wp_forward_call m runtime receiver owned method_args named_input kinds
      [("target",PtrOp);("name",PtrOp)] "fmt").

  Lemma wp_mixed client entry :
    fntbl_entry client (impl_client_mixed entry) -∗
    function mixed entry -∗ function mixed client.
  Proof.
    refine (direct mixed mixed_names client entry _ _ _); [done|intros; check_arguments|check_forwarder].
  Qed.

  Lemma wp_named client entry :
    fntbl_entry client (impl_client_named entry) -∗
    method mixed entry -∗ method mixed client.
  Proof.
    refine (named mixed mixed_names client entry _ _ _); [done|intros; check_arguments|check_forwarder].
  Qed.

  Lemma wp_six client entry :
    fntbl_entry client (impl_client_six entry) -∗ function six entry -∗ function six client.
  Proof.
    refine (direct six ["a";"b";"c";"d";"e";"f"] client entry _ _ _);
      [done|intros; check_arguments|check_forwarder].
  Qed.

  Lemma wp_steps client entry :
    fntbl_entry client (impl_client_steps entry) -∗ function steps entry -∗ function steps client.
  Proof.
    refine (direct steps step_names client entry _ _ _); [done|intros; check_arguments|check_forwarder].
  Qed.

  Lemma wp_method_steps client entry :
    fntbl_entry client (impl_client_method_steps entry) -∗ method steps entry -∗ method steps client.
  Proof.
    refine (named steps step_names client entry _ _ _); [done|intros; check_arguments|check_forwarder].
  Qed.
End Clients.
