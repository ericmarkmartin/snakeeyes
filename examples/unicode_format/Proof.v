From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import UnicodeFormat.
From SnakeEyes.CAPI Require Import Forward Vararg BuildInput BuildCall FormatArgs UnicodeFormat.
From SnakeEyes.Examples.UnicodeFormat Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition literal : list kind := [].
Definition one : list kind := [Pointer VaList.Object].
Definition pair : list kind := [Pointer VaList.Object; Pointer VaList.Object].
Definition width : list kind := [Number i32; Number i32; Pointer VaList.Object].
Definition narrow : list kind := [Number i32; Number i32; Pointer VaList.CString].
Definition wide : list kind := [Number i32; Number i32; Pointer VaList.WideString].
Definition fallback : list kind := [Pointer VaList.Object; Pointer VaList.CString].
Definition wide_fallback : list kind := [Pointer VaList.Object; Pointer VaList.WideString].
Definition numbers : list kind := [Number i64; Number u64; Number u32; Number i32].
Definition wide_numbers : list kind := [WideNumber true; WideNumber false].
Definition character : list kind := [Number i32].
Definition address : list kind := [Pointer VaList.VoidPtr].
Definition mixed : list kind := [Pointer VaList.Object; Pointer VaList.CString; Pointer VaList.Object; Number i64].

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Local Notation borrowed := (loans receiver unicode).
  Local Notation spec := (api m runtime receiver unicode owned).
  Local Notation forward := (wp_forward_direct runtime owned fmt args borrowed borrowed (operation m)).

  Lemma wp_literal client entry :
    fntbl_entry client (impl_client_literal entry) -∗
    spec literal entry -∗ spec literal client.
  Proof.
    refine (forward literal "fmt" [] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_one client entry :
    fntbl_entry client (impl_client_one entry) -∗
    spec one entry -∗ spec one client.
  Proof.
    refine (forward one "fmt" ["item"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_pair client entry :
    fntbl_entry client (impl_client_pair entry) -∗
    spec pair entry -∗ spec pair client.
  Proof.
    refine (forward pair "fmt" ["first";"second"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_width client entry :
    fntbl_entry client (impl_client_width entry) -∗
    spec width entry -∗ spec width client.
  Proof.
    refine (forward width "fmt" ["width";"precision";"item"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_narrow client entry :
    fntbl_entry client (impl_client_narrow entry) -∗
    spec narrow entry -∗ spec narrow client.
  Proof.
    refine (forward narrow "fmt" ["width";"precision";"data"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_wide client entry :
    fntbl_entry client (impl_client_wide entry) -∗
    spec wide entry -∗ spec wide client.
  Proof.
    refine (forward wide "fmt" ["width";"precision";"data"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_fallback client entry :
    fntbl_entry client (impl_client_fallback entry) -∗
    spec fallback entry -∗ spec fallback client.
  Proof.
    refine (forward fallback "fmt" ["item";"fallback"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_wide_fallback client entry :
    fntbl_entry client (impl_client_wide_fallback entry) -∗
    spec wide_fallback entry -∗ spec wide_fallback client.
  Proof.
    refine (forward wide_fallback "fmt" ["item";"fallback"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_numbers client entry :
    fntbl_entry client (impl_client_numbers entry) -∗
    spec numbers entry -∗ spec numbers client.
  Proof.
    refine (forward numbers "fmt" ["index";"count";"bits";"code"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_wide_numbers client entry :
    fntbl_entry client (impl_client_wide_numbers entry) -∗
    spec wide_numbers entry -∗ spec wide_numbers client.
  Proof.
    refine (forward wide_numbers "fmt" ["value";"bits"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_character client entry :
    fntbl_entry client (impl_client_character entry) -∗
    spec character entry -∗ spec character client.
  Proof.
    refine (forward character "fmt" ["ordinal"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_address client entry :
    fntbl_entry client (impl_client_address entry) -∗
    spec address entry -∗ spec address client.
  Proof.
    refine (forward address "fmt" ["pointer"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_mixed client entry :
    fntbl_entry client (impl_client_mixed entry) -∗
    spec mixed entry -∗ spec mixed client.
  Proof.
    refine (forward mixed "fmt" ["first";"data";"second";"index"] client entry _ _);
      [done|check_forwarder].
  Qed.

  Variable project : VaList.projection Σ.
  Local Notation via := (via_list m runtime receiver unicode owned project).

  Lemma wp_v client entry :
    fntbl_entry client (impl_client_v entry) -∗ via entry -∗ via client.
  Proof.
    refine (wp_forward_copy runtime owned fmt args borrowed borrowed (operation m) project
      "fmt" "args" client entry _). check_forwarder.
  Qed.
End Clients.
