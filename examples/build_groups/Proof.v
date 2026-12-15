From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed BuildPlan BuildUnits.
From SnakeEyes.CAPI Require Import Forward Vararg Reference BuildInput BuildCall BuildPlan.
From SnakeEyes.Examples.BuildGroups Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition objects := [Pointer VaList.Object; Pointer VaList.Object].
Definition mixed := [Pointer VaList.Object; Vararg.Number i32; Pointer VaList.CString; Vararg.Number i64].
Definition converters :=
  [Pointer VaList.Builder; Pointer VaList.VoidPtr; Pointer VaList.Builder; Pointer VaList.VoidPtr;
   Pointer VaList.Builder; Pointer VaList.VoidPtr; Pointer VaList.Builder; Pointer VaList.VoidPtr].

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable project : VaList.projection Σ.
  Local Notation spec := (api m runtime receiver owned).
  Local Notation va := (va_api m runtime receiver owned project).
  Local Notation forward := (wp_forward_direct runtime owned fmt args (before runtime receiver owned)
    (after receiver) (build m)).

  Lemma wp_objects client entry :
    fntbl_entry client (impl_client_objects entry) -∗
    spec objects entry -∗ spec objects client.
  Proof.
    refine (forward objects "fmt" ["key";"value"] client entry _ _); [done|check_forwarder].
  Qed.

  Lemma wp_mixed client entry :
    fntbl_entry client (impl_client_mixed entry) -∗
    spec mixed entry -∗ spec mixed client.
  Proof.
    refine (forward mixed "fmt" ["item";"count";"data";"size"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_callbacks client entry :
    fntbl_entry client (impl_client_callbacks entry) -∗
    spec converters entry -∗ spec converters client.
  Proof.
    refine (forward converters "fmt" ["a";"arg_a";"b";"arg_b";"c";"arg_c";"d";"arg_d"]
      client entry _ _); [done|check_forwarder].
  Qed.

  Lemma wp_vgroup client entry :
    fntbl_entry client (impl_client_vgroup entry) -∗ va entry -∗ va client.
  Proof.
    refine (wp_forward_copy runtime owned fmt args (before runtime receiver owned)
      (after receiver) (build m) project "fmt" "values" client entry _). check_forwarder.
  Qed.
End Clients.
