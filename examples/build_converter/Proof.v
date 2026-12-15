From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward Reference BuildInput BuildConverter.
Require SnakeEyes.CAPI.VaList.
From SnakeEyes.Examples.BuildConverter Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable project : VaList.projection Σ.

  Theorem wp_client t client api :
    fntbl_entry client (impl_client_convert api) -∗ direct t api -∗ direct t client.
  Proof.
    iIntros "#Hfn #Hapi !>" (f v k d Φ) "Hf Hv Hcb".
    iApply (wp_forward [("fmt",PtrOp);("make",PtrOp);("arg",PtrOp)] client api
      [val_of_loc f.1;val_of_loc v.1;val_of_loc v.2] with "Hfn").
    - check_forwarder.
    - check_arguments.
    - by iApply ("Hapi" $! f v k d Φ with "Hf Hv Hcb").
  Qed.

  Theorem wp_copy t client api :
    fntbl_entry client (impl_client_copy api) -∗
    via_copy project t api -∗ via_copy project t client.
  Proof.
    iIntros "#Hfn #Hapi !>" (f p k d Φ) "Hf Hp Hcb".
    iApply (wp_forward [("fmt",PtrOp);("values",PtrOp)] client api
      [val_of_loc f.1;val_of_loc p] with "Hfn").
    - check_forwarder.
    - check_arguments.
    - by iApply ("Hapi" $! f p k d Φ with "Hf Hp Hcb").
  Qed.

  Local Notation promote := (newref_spec runtime receiver owned).

  Lemma wp_retain k fresh :
    fntbl_entry k (impl_client_retain fresh) -∗ promote fresh -∗ promote k.
  Proof.
    iIntros "#Hfn #Hfresh !>" (p o w err) "Hp Hw".
    iApply (wp_forward_ptr k fresh p with "Hfn"). by iApply ("Hfresh" with "Hp Hw").
  Qed.

  (* Follow the actual function pointer passed by the client. Even N&
     preserves the input and returns a second reference. *)
  Theorem wp_with_retain t client convert api k fresh f d o w :
    fntbl_entry client (impl_client_with_retain convert k) -∗
    fntbl_entry convert (impl_client_convert api) -∗
    fntbl_entry k (impl_client_retain fresh) -∗
    direct t api -∗ promote fresh -∗ fmt t f -∗
    live_argument receiver d (Some o) -∗ runtime w None -∗
    WP call_pair client f.1 d {{ v, fmt t f ∗ ⌜val_to_loc v = Some d⌝ ∗
      live_argument receiver d (Some o) ∗ optional_ref owned (Some o) v ∗ runtime w None }}.
  Proof.
    iIntros "Hfn Hconvert Hk Hapi Hfresh Hf Hd Hw".
    iPoseProof (wp_client with "Hconvert Hapi") as "Hclient".
    iPoseProof (wp_retain with "Hk Hfresh") as "#Hretain".
    iPoseProof ("Hretain" with "Hd Hw") as "Hcb".
    iPoseProof (wp_convert t convert f k d with "Hclient Hf Hcb") as "Hcall".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr". iApply wps_return.
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.
End Clients.
