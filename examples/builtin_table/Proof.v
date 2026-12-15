From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BuiltinTable.
From SnakeEyes.CAPI Require Import Ternary Forward Stack AsciiConversion BuiltinTable.
From SnakeEyes.Examples.BuiltinTable Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {F : Type}.
  Variable startup : list (builtin F) -> iProp Σ.
  Variable function_of : F -> function.
  Variable valid : loc -> F -> iProp Σ.

  Lemma wp_append client api :
    fntbl_entry client (impl_client_append api) -∗
    append_api startup function_of valid api -∗ append_api startup function_of valid client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p h key f t Hkey) "Hp Hf Htable".
    iPoseProof ("Hapi" $! p h key f t with "[//] Hp Hf Htable") as "Hcall".
    iApply (wp_forward [("name", PtrOp); ("init", PtrOp)] client api
      [val_of_loc p.1; val_of_loc h] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_pair client api p q h k data f g t :
    valid_name data ->
    fntbl_entry client (impl_client_pair api) -∗
    append_api startup function_of valid api -∗ name (p,q) data -∗
    □ initializer_code function_of valid h f -∗ □ initializer_code function_of valid k g -∗
    startup t -∗ WP call_three client p (val_of_loc h) k
      {{ completed startup (p,(q/2)%Qp) (p,(q/2)%Qp) data f g t }}.
  Proof.
    iIntros (Hdata) "Hfn Hapi Hp Hf Hg Htable".
    iPoseProof (wp_two startup function_of valid api p q h k data f g t Hdata
      with "Hapi Hp Hf Hg Htable") as "Hcall".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc h; val_of_loc k] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? t' ? Ha Ht]; subst.
      inversion Ht as [|b ? u ? Hb Hu]; subst.
      inversion Hu as [|c ? s ? Hc Hs]; subst. inversion Hs; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗
        completed startup (p,(q/2)%Qp) (p,(q/2)%Qp) data f g t v)%I).
      iSplitL "Ha Hb Hc Hcall"; last first.
      { iIntros (v) "(Ha & Hb & Hc & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
      iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
      iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
      iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (first Hz) "H".
      iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct first; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
        iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
        iApply (wp_wand with "H"). iIntros (z) "H". iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc". by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc". by iFrame.
  Qed.
End Clients.
