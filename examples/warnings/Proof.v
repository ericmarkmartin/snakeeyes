From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Warnings.
From SnakeEyes.CAPI Require Import Ssize Unary Stack Forward Exception Warnings.
From SnakeEyes.Examples.Warnings Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : warning_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.

  Lemma wp_warn client api :
    fntbl_entry client (impl_client_warn api) -∗
    warn_api model runtime receiver api -∗ warn_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (c p v category msg n w Hpre) "Hc Hp Hw".
    iPoseProof ("Hapi" $! c p v category msg n w with "[//] Hc Hp Hw") as "Hcall".
    destruct Hpre as [Hv _]. unfold level in Hv.
    iApply (wp_forward [("category", PtrOp); ("text", PtrOp); ("level", IntOp ssize_t)]
      client api [val_of_loc c; val_of_loc p.1; v] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_explicit client api :
    fntbl_entry client (impl_client_explicit api) -∗
    explicit_api model runtime receiver api -∗ explicit_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (c p f v m r category msg file n modname registry w Hpre)
      "Hc Hp Hf Hm Hr Hw".
    iPoseProof ("Hapi" $! c p f v m r category msg file n modname registry w
      with "[//] Hc Hp Hf Hm Hr Hw") as "Hcall".
    destruct Hpre as [Hv _]. unfold integer in Hv.
    iApply (wp_forward [("category", PtrOp); ("text", PtrOp); ("filename", PtrOp);
      ("line", IntOp i32); ("modname", PtrOp); ("registry", PtrOp)] client api
      [val_of_loc c; val_of_loc p.1; val_of_loc f.1; v; val_of_loc m.1; val_of_loc r]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_capture client api take p msg w :
    fntbl_entry client (impl_client_capture take api) -∗
    warn_api model runtime receiver api -∗ get_raised_spec runtime exception_ref take -∗
    input p msg -∗ runtime w None -∗
    WP call_ptr client p.1 {{ capture model runtime exception_ref p msg w }}.
  Proof.
    iIntros "Hfn Hapi Htake Hp Hw".
    iPoseProof (wp_capture_start model runtime receiver exception_ref api take p msg w
      with "Hapi Htake Hp Hw") as "Hstart".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. iApply @wp_value.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc. iApply @wp_value.
    iApply (wp_wand with "Hstart"). iIntros (ignored) "Htake".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "Htake"). iIntros (z) "Hpost".
    iApply wps_return. iFrame "Hpost". by iApply (forget_pointer with "Ha").
  Qed.
End Clients.
