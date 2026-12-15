From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs CharMap UTF8Roundtrip.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Stack Reference Text Codecs CharMap UTF8Roundtrip.
From SnakeEyes.Examples.UTF8Roundtrip Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : charmap_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Let cm := codecs model.
  Let tm := strings cm.

  Lemma wp_from_utf8 client api :
    fntbl_entry client (impl_client_from_utf8 api) -∗
    conversion_spec model runtime receiver owned_ref FromBuffer api -∗
    decode_api model runtime receiver owned_ref client.
  Proof.
    rewrite decode_api_equiv.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iPoseProof (wp_default_call model runtime receiver owned_ref api p x w
      with "Hapi Hp Hw") as "H".
    iApply (wp_unary with "Hfn"). iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Harg"); first done. iIntros "Harg".
    iDestruct (forget_pointer _ _ Hframe with "Harg") as "Harg".
    iApply @wp_value. simpl. iApply @wp_value. simpl.
    iApply (wp_wand with "H"). iIntros (v) "H". iApply wps_return. by iFrame.
  Qed.

  Lemma wp_roundtrip client make drop decode api p x s w :
    fntbl_entry client (impl_client_roundtrip make drop decode) -∗
    fntbl_entry decode (impl_client_from_utf8 api) -∗
    encoder_spec cm runtime receiver owned_ref UTF8 make -∗
    conversion_spec model runtime receiver owned_ref FromBuffer api -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    text_arg tm receiver p w x s -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      object_post runtime owned_ref (roundtrip model release x s w) v }}.
  Proof.
    iIntros "Hfn Hhelper Hmake Hapi Hdrop Hloan Hp Hw".
    iPoseProof (wp_from_utf8 with "Hhelper Hapi") as "Hdecode".
    by iApply (wp_roundtrip_calls model runtime receiver owned_ref release
      client make decode drop p x s w with "Hfn Hmake Hdecode Hdrop Hloan Hp Hw").
  Qed.

  Corollary wp_roundtrip_text client make drop decode api p x s w :
    release_preserves_decoded model release -> utf8_exact cm w x s ->
    fntbl_entry client (impl_client_roundtrip make drop decode) -∗
    fntbl_entry decode (impl_client_from_utf8 api) -∗
    encoder_spec cm runtime receiver owned_ref UTF8 make -∗
    conversion_spec model runtime receiver owned_ref FromBuffer api -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    text_arg tm receiver p w x s -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned_ref (yields model s) v }}.
  Proof.
    iIntros (Hstable Hexact) "Hfn Hhelper Hmake Hapi Hdrop Hloan [Hp %Hview] Hw".
    iPoseProof (wp_roundtrip client make drop decode api p x s w
      with "Hfn Hhelper Hmake Hapi Hdrop Hloan [Hp] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Haction) "Hout".
    iExists out, after. iFrame. iPureIntro. destruct out; last done.
    eapply roundtrip_return; eassumption.
  Qed.

  Corollary wp_roundtrip_bad_scalar client make drop decode api p x s w :
    utf8_cache tm w x = None -> strict_handler cm w UTF8 None -> existsb surrogate s = true ->
    fntbl_entry client (impl_client_roundtrip make drop decode) -∗
    fntbl_entry decode (impl_client_from_utf8 api) -∗
    encoder_spec cm runtime receiver owned_ref UTF8 make -∗
    conversion_spec model runtime receiver owned_ref FromBuffer api -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    text_arg tm receiver p w x s -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, ⌜Runtime.Codecs.encode cm UTF8 None x s w (Raised e) after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hcache Hstrict Hbad) "Hfn Hhelper Hmake Hapi Hdrop Hloan Hp Hw".
    iPoseProof (wp_roundtrip client make drop decode api p x s w
      with "Hfn Hhelper Hmake Hapi Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Haction) "Hout".
    destruct (roundtrip_rejected model release x s w out after Hcache Hstrict Hbad Haction)
      as (e & -> & Henc). iDestruct "Hout" as "[$ Hw]". iExists e, after. by iFrame.
  Qed.
End Clients.
