From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack CFunctions.
From SnakeEyes.Examples.CFunctions Require Import Code.

Section Body.
  Context `{!refinedcG Σ}.

  (* Keep a linear postcondition for the single increment. This lets a
     caller observe its exact effect on a particular reference count. *)
  Lemma wp_echo_once client retain s p (P : iProp Σ) :
    has_layout_val s void* ->
    fntbl_entry client (impl_client_echo retain) -∗
    WP call_ptr retain p {{ _, P }} -∗
    WP callback_call client (s,p) {{ v, ⌜v = val_of_loc p⌝ ∗ P }}.
  Proof.
    iIntros (Hwidth) "Hfn Hcall".
    iApply (wp_call (val_of_loc client) [s;val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first done. constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      simpl. iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ ⌜v = val_of_loc p⌝ ∗ P)%I). iSplitL.
      + iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
        iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
        iApply (wp_wand with "Hcall"). iIntros (v) "HP".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb". iApply wps_return.
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iSplitL "Ha"; first by iExists s; iFrame.
        by iFrame.
      + iIntros (v) "(Ha & Hb & H)". by iFrame.
  Qed.
End Body.
