From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text PathConversion.
From SnakeEyes.Iris Require Import Contract PathConversion.
From SnakeEyes.CAPI Require Import Unary Binary Stack Reference PathConversion.
From SnakeEyes.Examples.PathConversion Require Import Code.

Definition converter_client kind :=
  match kind with BytesPath => impl_client_converter | TextPath => impl_client_decoder end.

Definition local_client kind :=
  match kind with BytesPath => impl_client_check_path | TextPath => impl_client_decode_path end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_path client api :
    fntbl_entry client (impl_client_path api) -∗
    path_api model runtime receiver owned_ref api -∗ path_api model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_converter kind client api :
    fntbl_entry client (converter_client kind api) -∗
    converter_api model runtime receiver owned_ref kind api -∗
    converter_api model runtime receiver owned_ref kind client.
  Proof.
    iIntros "#Hfn #Hapi".
    have Hbody : converter_client kind api = impl_client_converter api by destruct kind; done.
    rewrite Hbody. iSplit.
    - iDestruct "Hapi" as "[#Hconvert _]". iIntros "!>" (h p old x w) "Hh Hp Hw".
      iApply (wp_forward_pair with "Hfn"). iApply ("Hconvert" with "Hh Hp Hw").
    - iDestruct "Hapi" as "[_ #Hcleanup]". iIntros "!>" (p y w err) "Hp Hw".
      iApply (wp_forward_pair with "Hfn"). iApply ("Hcleanup" with "Hp Hw").
  Qed.

  (* The two clients share the same conversion and branch. The local
     pointer is owned on success and still uninitialized on failure. *)
  Local Lemma wp_convert_local kind client api h x w (Φ : val -> iProp Σ) :
    fntbl_entry client (local_client kind api) -∗
    converter_api model runtime receiver owned_ref kind api -∗
    path_input receiver h x -∗ runtime w None -∗
    (∀ a m old out after, ⌜convert model kind x w out after⌝ -∗ a ↦|void*| -∗
       output saved (strong owned_ref) m old out -∗
       path_input receiver h x -∗ runtime after (pending_error out) -∗
       WPs Goto (match out with Returned _ => "#2" | Raised _ => "#3" end)
         {{ local_blocks (local_client kind api) "receiver" "path" a m, local_post a m Φ }}) -∗
    WP call_ptr client h {{ Φ }}.
  Proof.
    iIntros "Hfn [#Hapi _] Hh Hw Hk".
    iApply (wp_one_local "receiver" "path" with "Hfn"); try by destruct kind.
    iIntros (a m Ha) "Ha Hm".
    iApply wps_goto. { destruct kind; rewrite /local_blocks lookup_fmap lookup_insert; done. }
    iNext. rewrite /subst_stmt /subst_l /subst /AddrOf /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc. iApply @wp_value.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct "Hm" as (old Hold Hm) "Hm".
    iPoseProof ("Hapi" $! h m old x w with "Hh [Hm] Hw") as "Hcall"; first by iFrame.
    iApply (wp_wand with "Hcall"). iIntros (status) "H".
    iDestruct "H" as (code Hcode) "[Hh H]".
    iDestruct "H" as (out after [-> Hconvert]) "[Hm Hw]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hcode).
    destruct out; iApply ("Hk" with "[//] Ha Hm Hh Hw").
  Qed.

  Local Lemma forget_saved p old : saved p old -∗ p ↦|void*|.
  Proof. iIntros "[%Hlayout Hp]". destruct Hlayout. iExists old. by iFrame. Qed.

  Lemma wp_check_path client api h x w :
    fntbl_entry client (impl_client_check_path api) -∗
    converter_api model runtime receiver owned_ref BytesPath api -∗
    path_input receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v, path_input receiver h x ∗ ∃ out after,
      ⌜convert model BytesPath x w out after⌝ ∗
      match out with
      | Raised e => ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime after (Some e)
      | Returned y => ⌜val_to_Z v i32 = Some 1 ∧ accepted model BytesPath after y⌝ ∗
          ∃ final, ⌜release model y None after final⌝ ∗ runtime final None
      end }}.
  Proof.
    iIntros "Hfn #Hapi Hh Hw".
    iApply (wp_convert_local BytesPath with "Hfn Hapi Hh Hw").
    iIntros (a m old out after Hconvert) "Ha Hm Hh Hw".
    rewrite /local_blocks /local_post. destruct out as [y|e].
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /AddrOf /=. wps_bind.
      iDestruct "Hapi" as "[_ #Hcleanup]".
      iPoseProof ("Hcleanup" $! m y after None with "Hm Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "H".
      iDestruct "H" as (code Hv) "(-> & Hm & Hfinal)".
      iDestruct "Hm" as (z Hz) "Hm".
      iApply wps_return. iFrame "Ha". iSplitL "Hm". { iApply (forget_saved with "Hm"). }
      iFrame "Hh". iExists (Returned y), after. iFrame "Hfinal". iSplit; first done.
      iPureIntro. split; first done. eapply converted; eassumption.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_return. iFrame "Ha". iSplitL "Hm".
      { iApply (forget_saved with "Hm"). }
      iFrame "Hh". iExists (Raised e), after. by iFrame.
  Qed.

  Lemma wp_decode_path client api h x w :
    fntbl_entry client (impl_client_decode_path api) -∗
    converter_api model runtime receiver owned_ref TextPath api -∗
    path_input receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ v, path_input receiver h x ∗
      object_post runtime owned_ref (convert model TextPath x w) v }}.
  Proof.
    iIntros "Hfn Hapi Hh Hw".
    iApply (wp_convert_local TextPath with "Hfn Hapi Hh Hw").
    iIntros (a m old out after Hconvert) "Ha Hm Hh Hw".
    rewrite /local_blocks /local_post. destruct out as [y|e].
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iDestruct "Hm" as (v) "[[%Hlayout Hm] Href]". destruct Hlayout as [Hm Hv].
      iDestruct "Href" as (p [Hptr Hnz]) "Href".
      iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hv|].
      iNext. iIntros (st) "Hm". have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hptr.
      rewrite Hcast. iApply wps_return. iFrame "Ha". iSplitL "Hm". { iExists v. by iFrame. }
      iFrame "Hh". iExists (Returned y), after. iSplit; first done. iFrame "Hw".
      iExists p. by iFrame.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_return. iFrame "Ha". iSplitL "Hm".
      { iApply (forget_saved with "Hm"). }
      iFrame "Hh". iExists (Raised e), after. iSplit; first done. iFrame.
      iPureIntro. apply val_to_of_loc.
  Qed.
End Clients.
