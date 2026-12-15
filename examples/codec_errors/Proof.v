From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Text UnicodeErrors CodecErrors.
From SnakeEyes.Iris Require Import Contract ObjectCall CodecErrors.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Binding ObjectCall UnicodeErrors CodecErrors.
From SnakeEyes.Examples.CodecErrors Require Import Code.

Definition handler_client op :=
  match op with
  | Strict => impl_client_strict
  | Ignore => impl_client_ignore
  | Replace => impl_client_replace
  | XMLRef => impl_client_xml
  | Backslash => impl_client_backslash
  | Name => impl_client_name
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : handler_model W O E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Let um := unicode model.

  Lemma wp_client op client api :
    fntbl_entry client (handler_client op api) -∗ codec_spec model runtime receiver owned_ref op api -∗
    codec_spec model runtime receiver owned_ref op client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w Hok) "Hp Hw".
    have Hbody : handler_client op api = impl_client_ignore api by destruct op; done.
    rewrite Hbody. iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Corollary wp_strict_client client api p x w :
    fntbl_entry client (impl_client_strict api) -∗
    codec_spec model runtime receiver owned_ref Strict api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, runtime after (Some e) }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw". iApply (wp_strict with "[Hfn Hapi] Hp Hw").
    iApply (wp_client Strict with "Hfn Hapi").
  Qed.

  (* A failed byte span always gets one U+FFFD, independent of its width. *)
  Corollary wp_replace_decode client api p x w e input data :
    error_instance um DecodeError w x e ->
    read_member um DecodeError Input w e = Returned (input, data) ->
    fntbl_entry client (impl_client_replace api) -∗
    codec_spec model runtime receiver owned_ref Replace api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      object_post runtime owned_ref (λ out after, match out with
        | Returned result => answer_view model after result [65533] (endpoint_value model End w e data)
        | Raised _ => True%type
        end) v }}.
  Proof.
    iIntros (Hx Hinput) "Hfn Hapi Hp Hw".
    iPoseProof (wp_client Replace with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_handler model runtime receiver owned_ref Replace client p x w
      (replace_decode_ok model _ _ _ _ Hx) with "Hclient Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hout) "Hout". iExists out, after. iFrame.
    iPureIntro. destruct out; last done. eapply replace_decode; eassumption.
  Qed.

  Definition ignored data n (out : api_result O E) after :=
    match out with
    | Returned result => answer_view model after result [] (clip End (character_count data) n)
    | Raised _ => True
    end.

  (* The setter stores a signed index and always returns zero for this
     kind. On success the handler returns ("", clipped end) with a new
     strong reference. Empty input gives zero even for a positive index. *)
  Lemma wp_ignore_through client ignore set p i x e (n : py_ssize_t (max_int ssize_t))
      w input data :
    val_to_Z i ssize_t = Some (ssize_value n) ->
    error_instance um DecodeError w x e ->
    read_member um DecodeError Input w e = Returned (input, data) ->
    fntbl_entry client (impl_client_ignore_through ignore set) -∗
    set_position_spec um runtime receiver DecodeError End set -∗
    codec_spec model runtime receiver owned_ref Ignore ignore -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗
      object_post runtime owned_ref (ignored data (ssize_value n)) v }}.
  Proof.
    iIntros (Hi Hx Hinput) "Hfn #Hset #Hignore Hp Hw".
    iApply (wp_indexed ssize_t _ _ _ (ssize_value n) with "Hfn"); first done.
    iIntros (a b blocks Ha Hb) "Ha Hb".
    have Hlen := val_to_Z_length _ _ _ Hi.
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha");
      [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st1) "Ha". rewrite mem_cast_id_loc.
    iApply (wp_deref with "Hb"); [by right|apply val_to_of_loc|exact Hb|exact Hlen|].
    iNext. iIntros (st2) "Hb". rewrite (mem_cast_id_int _ _ _ Hi).
    iPoseProof ("Hset" $! p i x e n w None with "[] [] Hp Hw") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (status) "(Hp & %Hstatus & Hmid)".
    iDestruct "Hmid" as (mid Hset) "Hw".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha");
      [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st3) "Ha". rewrite mem_cast_id_loc.
    iPoseProof (run_ignore_after_set model (max_int i32) runtime receiver
      (object_binding owned_ref (call_ptr ignore)) p x w e n mid input data Hset Hinput
      with "Hignore Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (out) "(Href & Hp & Hafter)".
    iDestruct "Hafter" as (after Hdata) "Hw".
    iApply wps_return. iSplitL "Ha".
    { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
    iSplitL "Hb". { iExists i. by iFrame. }
    iFrame "Hp". rewrite object_post_equiv. iExists out, after. iSplit; first done.
    rewrite -result_reference_equiv. iFrame.
  Qed.
End Clients.
