From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExitCallbacks.
From SnakeEyes.Iris Require Import Contract ExitCallbacks.
From SnakeEyes.CAPI Require Import Binding Unary Binary Stack Forward ExitCallbacks.
From SnakeEyes.Examples.ExitCallbacks Require Import Code.

Section Clients.
  Context {W : Type} `{!refinedcG Σ}.
  Variable ops : exit_model W loc.
  Variable runtime host : W -> iProp Σ.
  Variable accepted completed : loc -> iProp Σ.
  Local Notation register := (at_exit_api ops runtime host accepted completed).
  Local Notation cleanup := (cleanup_callback ops host completed).

  Lemma wp_register client api :
    fntbl_entry client (impl_client_register api) -∗ register api -∗ register client.
  Proof.
    iIntros "#Hfn #Hapi !>" (f P w Hf Hopen) "Hcb HP Hw".
    iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" $! f P w with "[//] [//] Hcb HP Hw").
  Qed.

  (* An inert callback needs no Python state. Its payload can be
     returned to the completion predicate after the call. *)
  Lemma wp_noop f (P : iProp Σ) :
    (forall w, call_exit ops f w w) ->
    fntbl_entry f impl_client_noop -∗ (P -∗ completed f) -∗ cleanup f P.
  Proof.
    iIntros (Hnoop) "Hfn Hcomplete". iIntros (w) "HP Hw".
    iApply (wp_call (val_of_loc f) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->. simpl.
    iExists (λ _, (completed f ∗ host w)%I). iSplitL "Hcomplete HP Hw".
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. iApply wps_return. iFrame "Hw". iApply ("Hcomplete" with "HP").
    - iIntros (?) "H". iSplitR; first done. iSplitR; first done. iExists w.
      iSplit; last done. iPureIntro. by split.
  Qed.

  Theorem wp_pair client api f g P Q w :
    valid_address f -> valid_address g -> registration_open ops w ->
    fntbl_entry client (impl_client_pair api) -∗ register api -∗
    cleanup f P -∗ P -∗ cleanup g Q -∗ Q -∗ runtime w -∗
    WP call_pair client f g {{ pair_reply ops runtime host accepted completed f g P Q w }}.
  Proof.
    iIntros (Hf Hg Hopen) "Hfn Hapi Hfirst HP Hsecond HQ Hw".
    iPoseProof (wp_pair_calls ops runtime host accepted completed api f g P Q w Hf Hg Hopen
      with "Hapi Hfirst HP Hsecond HQ Hw") as "Hcalls".
    iApply (wp_call (val_of_loc client) [val_of_loc f; val_of_loc g] with "Hfn").
    - apply val_to_of_loc.
    - repeat (constructor; [apply val_of_loc_n_length|]). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (local_post a b (pair_reply ops runtime host accepted completed f g P Q w)).
      iSplitL "Ha Hb Hcalls"; last (iIntros (v) "(Ha & Hb & H)"; by iFrame).
      rewrite /local_post. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wp_wand with "Hcalls"). iIntros (v) "H".
      iDestruct "H" as (first Hv) "H". rewrite /exit_status in Hv.
      iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct first; simpl.
      + do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        wps_bind. iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iApply (wp_wand with "H"). iIntros (v') "H".
        iDestruct "H" as (second Hv') "H". rewrite /exit_status in Hv'.
        iApply (wps_if _ _ _ _ _ _ _ _ Hv'). destruct second; simpl.
        * do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
          iApply wps_return. iFrame "Ha Hb". iExists Both. by iFrame.
        * iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
          iApply wps_return. iFrame "Ha Hb". iExists FirstOnly. by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
        iApply wps_return. iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iFrame "Ha Hb". iExists Neither. by iFrame.
  Qed.
End Clients.
