From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringFormat SysOutput.
From SnakeEyes.Iris Require Import SysOutput.
From SnakeEyes.CAPI Require Import Binary Forward Stack AsciiConversion SysOutput.
From SnakeEyes.Examples.SysOutput Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : output_model W O E.
  Variable runtime : W -> option E -> iProp Σ.

  Local Lemma wp_out which channel client api :
    fntbl_entry client (void_forwarder [("receiver", PtrOp); ("value", PtrOp)] api) -∗
    output_api m runtime which channel api -∗ output_api m runtime which channel client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q fmt pat arg w saved Hfmt) "Hp Hq Hw".
    iPoseProof ("Hapi" $! p q fmt pat arg w saved with "[//] Hp Hq Hw") as "H".
    iApply (wp_forward_void _ client api [val_of_loc p.1; val_of_loc q.1] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_write_stdout client api :
    fntbl_entry client (impl_client_write_stdout api) -∗
    output_api m runtime Write Stdout api -∗ output_api m runtime Write Stdout client.
  Proof. apply wp_out. Qed.

  Lemma wp_write_stderr client api :
    fntbl_entry client (impl_client_write_stderr api) -∗
    output_api m runtime Write Stderr api -∗ output_api m runtime Write Stderr client.
  Proof. apply wp_out. Qed.

  Lemma wp_format_stdout client api :
    fntbl_entry client (impl_client_format_stdout api) -∗
    output_api m runtime Format Stdout api -∗ output_api m runtime Format Stdout client.
  Proof. apply wp_out. Qed.

  Lemma wp_format_stderr client api :
    fntbl_entry client (impl_client_format_stderr api) -∗
    output_api m runtime Format Stderr api -∗ output_api m runtime Format Stderr client.
  Proof. apply wp_out. Qed.

  Lemma wp_mirror client first next p q fmt pat arg w saved :
    parse fmt = Some pat ->
    fntbl_entry client (impl_client_mirror next first) -∗
    output_api m runtime Write Stdout first -∗ output_api m runtime Format Stderr next -∗
    name p fmt -∗ name q arg -∗ runtime w saved -∗
    WP call_pair client p.1 q.1 {{ _, paired_post m runtime name p q fmt pat arg w saved }}.
  Proof.
    iIntros (Hfmt) "Hfn Hfirst Hnext Hp Hq Hw".
    iPoseProof (wp_mirror_calls m runtime first next p q fmt pat arg w saved Hfmt
      with "Hfirst Hnext Hp Hq Hw") as "H".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "H"). iIntros (u) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply wps_return. iFrame "H". iSplitL "Ha".
    - by iApply (forget_pointer with "Ha").
    - by iApply (forget_pointer with "Hb").
  Qed.
End Clients.
