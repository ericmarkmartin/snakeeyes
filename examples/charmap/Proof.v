From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs CodecRegistry CharMap.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Nullary Unary Binary Ternary Forward CString Reference CharMap.
From SnakeEyes.Examples.CharMap Require Import Code.
Require SnakeEyes.Runtime.StatefulDecode.

Definition conversion_client op :=
  match op with
  | FromBuffer => impl_client_from_object
  | Legacy Encode AnyObject => impl_client_as_encoded_object
  | Legacy Decode AnyObject => impl_client_as_decoded_object
  | Legacy Encode UnicodeOnly => impl_client_as_encoded_unicode
  | Legacy Decode UnicodeOnly => impl_client_as_decoded_unicode
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : charmap_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_map client api :
    fntbl_entry client (impl_client_build api) -∗ map_spec model runtime receiver owned_ref api -∗
    map_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_encode client api :
    fntbl_entry client (impl_client_encode api) -∗
    charmap_encode_spec model runtime receiver owned_ref api -∗
    charmap_encode_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p q] args w) "Ha Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Ha Hw").
  Qed.

  Lemma wp_decode client api :
    fntbl_entry client (impl_client_decode api) -∗
    charmap_decode_spec model runtime receiver owned_ref api -∗
    charmap_decode_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[[p n] q] r] args w) "Ha Hw".
    iDestruct "Ha" as "((%Hsize & Hbuf) & Htable & Herrors)". simpl in Hsize.
    iPoseProof ("Hapi" $! (((p,n),q),r) args w with "[Hbuf Htable Herrors] Hw") as "Hcall";
      first by iFrame.
    iApply (wp_forward [("data", PtrOp); ("size", IntOp ssize_t); ("mapping", PtrOp);
      ("errors", PtrOp)] client api [val_of_loc p; n; val_of_loc q; val_of_loc r]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_convert op client api :
    fntbl_entry client (conversion_client op api) -∗
    conversion_spec model runtime receiver owned_ref op api -∗
    conversion_spec model runtime receiver owned_ref op client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[p [q frac]] r] args w) "Ha Hw".
    have Hbody : conversion_client op api = impl_client_from_object api
      by destruct op as [|[] []]; done.
    rewrite Hbody. iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" with "Ha Hw").
  Qed.

  Lemma wp_default client api :
    fntbl_entry client (impl_client_default api) -∗ default_spec api -∗ default_spec client.
  Proof.
    iIntros "#Hfn #Hapi !>". iApply (wp_forward_nullary with "Hfn"). done.
  Qed.

  (* Pass the shared constant directly to PyUnicode_FromEncodedObject.
     No copy of the name or exclusive ownership of the string is needed. *)
  Lemma wp_default_decode client from get p x input data w :
    buffer (codecs model) Bytes w x = Some input ->
    StatefulDecode.parse StatefulDecode.U8 StatefulDecode.Native false input = Some (data, []) ->
    fntbl_entry client (impl_client_default_decode from get) -∗
    conversion_spec model runtime receiver owned_ref FromBuffer from -∗ default_spec get -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned_ref (yields model data) v }}.
  Proof.
    iIntros (Hx Hparse) "Hfn #Hfrom #Hget Hp Hw". iApply (wp_unary with "Hfn").
    iIntros (frame blocks Hframe) "Harg". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right|apply val_to_of_loc|exact Hframe|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "Hget"). iIntros (ptr) "Hname".
    iDestruct "Hname" as (q frac [Hv [Hnz Hfrac]]) "Hname".
    destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    iApply @wp_value. simpl.
    iPoseProof (wp_default_bytes model runtime receiver owned_ref from p q frac x input data w Hx Hparse
      with "Hfrom Hp Hname Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & _ & Hpost)".
    iApply wps_return. iFrame "Hp Hpost". iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.
End Clients.
