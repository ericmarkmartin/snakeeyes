From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import NativeSignals.
From SnakeEyes.Iris Require Import Contract NativeSignals.
From SnakeEyes.CAPI Require Import Forward Stack Binding NativeSignals.
From SnakeEyes.Examples.NativeSignals Require Import Code.

Section Clients.
  Context {H : Type} `{!refinedcG Σ}.
  Variable encoding : handler_encoding H.
  Variable can_set : Z -> native_handler H -> bool -> Prop.
  Variable slot : Z -> Qp -> option (signal_action H) -> iProp Σ.
  Variable code : Z -> H -> iProp Σ.
  Local Notation address := (λ h, handler_address encoding (Some h)).

  Lemma wp_get client api :
    fntbl_entry client (impl_client_get api) -∗
    getsig_api encoding slot api -∗ getsig_api encoding slot client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n q old Hv) "Hslot". rewrite /number_arg in Hv.
    iApply (wp_forward [("number", IntOp i32)] client api [v] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" $! v n q old with "[//] Hslot").
  Qed.

  Lemma wp_set client api :
    fntbl_entry client (impl_client_set api) -∗
    setsig_api encoding can_set slot code api -∗ setsig_api encoding can_set slot code client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n old h Hv) "Hsafe Hslot". rewrite /number_arg in Hv.
    iApply (wp_forward [("number", IntOp i32); ("handler", PtrOp)] client api
      [v; val_of_loc (address h)] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! v n old h with "[//] Hsafe Hslot").
  Qed.

  Theorem wp_set_then_get client get set v n old h :
    number_arg v n ->
    fntbl_entry client (impl_client_set_then_get get set) -∗
    setsig_api encoding can_set slot code set -∗ getsig_api encoding slot get -∗
    handler_safe code n h -∗ slot n 1 old -∗
    WP call_setsig encoding client v h {{
      set_read_post can_set slot (handler_result encoding) n old h }}.
  Proof.
    iIntros (Hv) "Hfn Hset Hget Hsafe Hslot".
    iPoseProof (wp_set_read_calls encoding can_set slot code set get v n old h Hv
      with "Hset Hget Hsafe Hslot") as "Hcalls".
    rewrite /number_arg in Hv.
    iApply (wp_call (val_of_loc client) [v; val_of_loc (address h)] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ z, (a ↦|it_layout i32| ∗ b ↦|void*| ∗
        set_read_post can_set slot (handler_result encoding) n old h z)%I).
      iSplitL "Ha Hb Hcalls"; last (iIntros (z) "(Ha & Hb & H)"; by iFrame).
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iApply (wp_wand with "Hcalls"). iIntros (u) "Hget".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hget"). iIntros (z) "H". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha". by iFrame.
  Qed.
End Clients.
