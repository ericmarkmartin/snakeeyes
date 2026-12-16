From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringBuffers SysOutput UnicodeFormat.
From SnakeEyes.CAPI Require Import Binary Stack Forward Reference Exception Vararg BuildInput
  FormatArgs FormatStream.
From SnakeEyes.Examples.FormatStream Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition one := [Pointer VaList.Object].
Definition fields := [Pointer VaList.Object; Pointer VaList.Object; Number i64].

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : output_model W O E.
  Variable buffers : buffer_model W O loc E.
  Variable u : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode : loc -> O -> iProp Σ.
  Variable owned_error : loc -> E -> iProp Σ.
  Local Notation output := (api m buffers u runtime receiver unicode).

  Lemma wp_stdout client entry :
    fntbl_entry client (impl_client_out entry) -∗
    output Stdout one entry -∗ output Stdout one client.
  Proof.
    refine (wp_out m buffers u runtime receiver unicode Stdout one client entry
      "fmt" ["item"] _ _); [done|check_forwarder].
  Qed.

  Lemma wp_stderr client entry :
    fntbl_entry client (impl_client_err entry) -∗
    output Stderr one entry -∗ output Stderr one client.
  Proof.
    refine (wp_out m buffers u runtime receiver unicode Stderr one client entry
      "fmt" ["item"] _ _); [done|check_forwarder].
  Qed.

  Lemma wp_stdout_fields client entry :
    fntbl_entry client (impl_client_out_fields entry) -∗
    output Stdout fields entry -∗ output Stdout fields client.
  Proof.
    refine (wp_out m buffers u runtime receiver unicode Stdout fields client entry
      "fmt" ["x";"y";"index"] _ _); [done|check_forwarder].
  Qed.

  Lemma wp_stderr_fields client entry :
    fntbl_entry client (impl_client_err_fields entry) -∗
    output Stderr fields entry -∗ output Stderr fields client.
  Proof.
    refine (wp_out m buffers u runtime receiver unicode Stderr fields client entry
      "fmt" ["x";"y";"index"] _ _); [done|check_forwarder].
  Qed.

  Theorem wp_capture client entry take f p x saved w :
    fntbl_entry client (impl_client_capture take entry) -∗
    output Stdout one entry -∗ get_raised_spec runtime owned_error take -∗
    given receiver unicode one (f,[val_of_loc p]) x -∗ runtime w saved -∗
    WP call_pair client f.1 p {{ captured m buffers u runtime receiver unicode owned_error
      Stdout one f [val_of_loc p] x saved w }}.
  Proof.
    iIntros "Hfn Hentry Htake Hin Hw".
    iPoseProof (wp_capture_calls m buffers u runtime receiver unicode owned_error
      Stdout one entry take f [val_of_loc p] x saved w with "Hentry Htake Hin Hw") as "H".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "H"). iIntros (z) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "H"). iIntros (v) "H".
    iApply wps_return. iFrame "H".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.
End Clients.
