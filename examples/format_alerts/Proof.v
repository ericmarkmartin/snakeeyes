From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import FormattedErrors UnicodeFormat.
From SnakeEyes.CAPI Require Import Forward Ternary Stack Reference Exception Vararg
  BuildInput FormatArgs FormatAlerts.
From SnakeEyes.Examples.FormatAlerts Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition one := [Pointer VaList.Object].
Definition fields := [Pointer VaList.Object; Pointer VaList.Object; Number i64].

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode : loc -> O -> iProp Σ.
  Variable em : error_format W O E.
  Variable wm : warning_format W O E.
  Variable owned_error : loc -> E -> iProp Σ.
  Local Notation error := (error_api m runtime receiver unicode em).
  Local Notation warn := (warning_api m runtime receiver unicode wm).

  Lemma wp_one client entry :
    fntbl_entry client (impl_client_one entry) -∗ error one entry -∗ error one client.
  Proof.
    refine (wp_error m runtime receiver unicode em one client entry "cls" "fmt" ["item"] _ _);
      [done|check_forwarder].
  Qed.

  Lemma wp_fields client entry :
    fntbl_entry client (impl_client_fields entry) -∗
    error fields entry -∗ error fields client.
  Proof.
    refine (wp_error m runtime receiver unicode em fields client entry "cls" "fmt"
      ["first";"second";"index"] _ _); [done|check_forwarder].
  Qed.

  Lemma wp_list project client entry :
    fntbl_entry client (impl_client_list entry) -∗
    cursor_api m runtime receiver unicode em project entry -∗
    cursor_api m runtime receiver unicode em project client.
  Proof.
    refine (wp_cursor m runtime receiver unicode em project client entry "cls" "fmt" "args" _).
    check_forwarder.
  Qed.

  Lemma wp_capture client api take h f p cls x saved w :
    fntbl_entry client (impl_client_capture take api) -∗
    error one api -∗ get_raised_spec runtime owned_error take -∗
    present receiver h cls -∗ given receiver unicode one f [val_of_loc p] x -∗
    runtime w saved -∗
    WP call_three client h (val_of_loc f.1) p
      {{ captured m runtime receiver unicode em owned_error one h f [val_of_loc p] cls x saved w }}.
  Proof.
    iIntros "Hfn Hapi Htake Hcls Hin Hw".
    iPoseProof (wp_capture_calls m runtime receiver unicode em owned_error one api take
      h f [val_of_loc p] cls x saved w with "Hapi Htake Hcls Hin Hw") as "H".
    iApply (wp_three _ PtrOp with "Hfn"); first apply val_of_loc_n_length.
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    rewrite /three_env /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "H"). iIntros (v) "[_ H]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "H"). iIntros (z) "H".
    iApply wps_return. iFrame "H".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    by iApply (forget_pointer with "Hc").
  Qed.

  Lemma wp_warning client entry :
    fntbl_entry client (impl_client_warning entry) -∗
    warn WarnFormat one entry -∗ warn WarnFormat one client.
  Proof.
    refine (wp_warn m runtime receiver unicode wm WarnFormat one client entry
      "category" "level" "fmt" ["item"] _ _); [done|check_forwarder].
  Qed.

  Lemma wp_warning_fields client entry :
    fntbl_entry client (impl_client_warning_fields entry) -∗
    warn WarnFormat fields entry -∗ warn WarnFormat fields client.
  Proof.
    refine (wp_warn m runtime receiver unicode wm WarnFormat fields client entry
      "category" "level" "fmt" ["first";"second";"index"] _ _); [done|check_forwarder].
  Qed.

  Lemma wp_resource client entry :
    fntbl_entry client (impl_client_resource entry) -∗
    warn Resource one entry -∗ warn Resource one client.
  Proof.
    refine (wp_warn m runtime receiver unicode wm Resource one client entry
      "source" "level" "fmt" ["item"] _ _); [done|check_forwarder].
  Qed.
End Clients.
