From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result DictMerge.
From SnakeEyes.Iris Require Import Contract DictMerge.
From SnakeEyes.CAPI Require Import Binary Ternary Forward Stack Status Binding DictMerge.
From SnakeEyes.Examples.DictMerge Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : merge_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Lemma wp_merge source client api :
    fntbl_entry client
      (match source with FromMapping => impl_client_merge api | FromPairs => impl_client_merge_pairs api end) -∗
    merge_api model runtime receiver source api -∗ merge_api model runtime receiver source client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q f d x replace w Hd Hf) "Hp Hq Hw".
    iPoseProof ("Hapi" $! p q f d x replace w with "[//] [//] Hp Hq Hw") as "Hcall".
    destruct Hf as [n [Hf _]]. destruct source;
      iApply (wp_forward [("receiver", PtrOp); ("value", PtrOp); ("replace", IntOp i32)]
        client api [val_of_loc p; val_of_loc q; f] with "Hfn Hcall");
      [check_forwarder|check_arguments|check_forwarder|check_arguments].
  Qed.

  Lemma wp_update client api :
    fntbl_entry client (impl_client_update api) -∗
    update_api model runtime receiver api -∗ update_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q f d x replace w Hd Hf) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! p q f d x replace w with "[//] [//] Hp Hq Hw").
  Qed.

  Definition layers_post p q r d defaults changes w v : iProp Σ :=
    (receiver p d ∗ receiver q defaults ∗ receiver r changes ∗
      status_post runtime (apply_layers model d defaults changes w) v)%I.

  (* The target can alias either input. The second call uses the world
     after all iterator callbacks, writes and cleanup in the first. *)
  Lemma wp_layers client merge_pairs update p q r d defaults changes w :
    valid_target model d w ->
    fntbl_entry client (impl_client_apply_layers merge_pairs update) -∗
    merge_api model runtime receiver FromPairs merge_pairs -∗
    update_api model runtime receiver update -∗
    receiver p d -∗ receiver q defaults -∗ receiver r changes -∗ runtime w None -∗
    WP call_three client p (val_of_loc q) r {{ layers_post p q r d defaults changes w }}.
  Proof.
    iIntros (Hd) "Hfn #Hpairs #Hupdate Hp Hq Hr Hw".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q; val_of_loc r] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? t ? Ha Ht]; subst.
      inversion Ht as [|b ? u ? Hb Hu]; subst.
      inversion Hu as [|c ? s ? Hc Hs]; subst. inversion Hs; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗
        layers_post p q r d defaults changes w v)%I).
      iSplitL "Ha Hb Hc Hp Hq Hr Hw"; last first.
      { iIntros (v) "(Ha & Hb & Hc & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha");
        [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hb");
        [by right|apply val_to_of_loc|exact Hb|apply val_of_loc_n_length|].
      iNext. iIntros (st') "Hb". rewrite mem_cast_id_loc. iApply @wp_value. simpl.
      iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof ("Hpairs" $! p q (i2v 0 i32) d defaults false w with "[] [] Hp Hq Hw")
        as "Hcall"; [done|by iPureIntro; exists 0|].
      iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
      iDestruct "Hpost" as (out Hz) "(Hp & Hq & Hpost)".
      iDestruct "Hpost" as (mid Hfirst) "Hw".
      iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct out as [[]|e]; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Ha");
          [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
        iNext. iIntros (st1) "Ha". rewrite mem_cast_id_loc.
        iApply (wp_deref with "Hc");
          [by right|apply val_to_of_loc|exact Hc|apply val_of_loc_n_length|].
        iNext. iIntros (st2) "Hc". rewrite mem_cast_id_loc.
        iPoseProof ("Hupdate" $! p r tt d changes true mid with "[] [//] Hp Hr Hw")
          as "Hcall"; first (iPureIntro; exact (proj2 Hfirst)).
        iApply (wp_wand with "Hcall"). iIntros (z) "Hpost".
        iDestruct "Hpost" as (result Hstatus) "(Hp & Hr & Hpost)".
        iDestruct "Hpost" as (after Hsecond) "Hw". iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
        iFrame "Ha Hb Hc Hp Hq Hr". iExists result, after. rewrite int_result_equiv.
        iFrame. iSplit; last done. iPureIntro. by exists (Returned tt), mid.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
        iFrame "Ha Hb Hc Hp Hq Hr". iExists (Raised e), mid. iFrame. iSplit; last done.
        iPureIntro. by exists (Raised e), mid.
  Qed.
End Clients.
