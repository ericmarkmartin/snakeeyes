From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch CheckedPointer.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Ltac cancel_jump :=
  iApply wps_goto; [by rewrite lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Body.
  Context `{!refinedcG Σ}.

  (* This control-flow rule also supports a one-shot allocation, e.g.
     a cache hit whose exact address must be returned on cancellation. *)
  Lemma wp_cancel_calls client make drop iv n (Φ : val -> iProp Σ) :
    val_to_Z iv i64 = Some n ->
    fntbl_entry client (impl_client_tuple_cancel drop make) -∗
    WP Call (Val make) [Val iv] {{ on_pointer (Φ (i2v (-1) i32))
      (λ p, WP call_ptr drop p {{ _, Φ (i2v 0 i32) }}) }} -∗
    WP Call (Val client) [Val iv] {{ Φ }}.
  Proof.
    iIntros (Hiv) "Hfn Hmake".
    iApply (wp_call (val_of_loc client) [iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hiv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|? ?]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Hm _]".
      iExists (λ v, (a ↦|it_layout i64| ∗ m ↦|void*| ∗ Φ v)%I). iSplitL; last first.
      { iIntros (v) "(Ha & Hm & H)". by iFrame. }
      cancel_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Ha Hiv with "Ha"). iIntros "Ha".
      iPoseProof (forget_int _ _ _ _ Ha Hiv with "Ha") as "Ha".
      iApply (wp_wand with "Hmake"). iIntros (v) "H".
      iApply (wps_pointer_branch with "Hm H"). iSplit.
      + iIntros "Hm H". cancel_jump. cancel_jump. wps_bind.
        iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
        iApply wps_return. by iFrame.
      + iIntros (p Hm) "Hm Hdrop". cancel_jump. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Hm with "Hm"). iIntros "Hm".
        iApply (wp_wand with "Hdrop"). iIntros (u) "H".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        iApply wps_return. iFrame "Ha H". by iApply (forget_pointer with "Hm").
  Qed.
End Body.
