From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed Branch Unary TemporaryInt.
From SnakeEyes.Examples.ListPop Require Import Code.

(* Indexed first call, followed by the same branch, saved scalar and
   unconditional release used for unary temporary objects. *)
Lemma wp_pop_measure `{!refinedcG Σ} client pop measure dec p iv n Φ :
  val_to_Z iv ssize_t = Some n ->
  fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
  WP call_index pop p iv {{ integer_steps ssize_t (call_ptr measure) dec Φ }} -∗
  WP call_index client p iv {{ Φ }}.
Proof.
  iIntros (Hi) "Hfn Hpop".
  iApply (wp_call (val_of_loc client) [val_of_loc p; iv] with "Hfn").
  - apply val_to_of_loc.
  - constructor; first apply val_of_loc_n_length.
    constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
  - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
    inversion Hlayout as [|a ? first ? Ha Hfirst]; subst.
    inversion Hfirst as [|b ? rest ? Hb Hend]; subst. inversion Hend; subst.
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|v [|c [|? ?]]]; try discriminate. simpl.
    iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hv & Hc & _)".
    iExists (λ r, (a ↦|void*| ∗ b ↦|it_layout ssize_t| ∗
                    v ↦|it_layout ssize_t| ∗ c ↦|void*| ∗ Φ r)%I).
    iSplitL; last first.
    { iIntros (r) "(Ha & Hb & Hv & Hc & Hr)". by iFrame. }
    iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
    iApply (wp_wand with "Hpop"). iIntros (z) "H".
    iApply (wps_choose_temporary ssize_t (call_ptr measure) dec Φ with "Hc H"). iSplit.
    + iIntros "Hc Hnull".
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. wps_bind. iApply wp_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
      iApply wps_return. by iFrame.
    + iIntros (h Hc) "Hc Hread".
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. wps_bind.
      iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
      iApply (wp_wand with "Hread"). iIntros (r) "Hsaved".
      iApply (wps_save_release ssize_t dec Φ _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
      iIntros "Hc Hv Hpost". by iFrame.
Qed.
