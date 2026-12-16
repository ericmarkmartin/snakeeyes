From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch StringBuffers.
From SnakeEyes.CPython Require Import TruthOps UnicodeInline UTF8ViewCode UTF8ViewFrame
   UTF8ViewRead UTF8ViewSlot UTF8ViewEnsure.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Export.
  Context `{!refinedcG Σ}.
  Implicit Types (K : loc -> Z -> iProp Σ).

  Lemma wps_view_failure e a b p q old K (early : bool) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ size_out q old None -∗ K NULL_loc (-1) -∗
    WPs (if{PtrOp, Some (if early then "#12" else "#7")}: use{PtrOp} (Val b)
      then Goto (if early then "#13" else "#8") else Goto (if early then "#14" else "#9"))
      {{ view_blocks e a b, local_post a b (view_result q old K) }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hslot HK".
    iPoseProof (read_view_error (a ↦ val_of_loc p)) as "#Hread".
    iApply (wps_view_slot _ _ _ _ _ _ _ _ _ _ _ Hb with "Hread Ha Hb Hslot");
      [by destruct early|by destruct early|].
    iIntros "Ha Hb Hslot". iApply (wps_goto _ _ _ (Return NULL_loc)); first by destruct early.
    iNext. iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    rewrite /local_post /view_result. iFrame. done.
  Qed.

  Lemma wps_view_borrow e a b p q old K :
    has_layout_loc a void* -> has_layout_loc b void* ->
    view_entries (ve_links e) -∗
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ size_out q old None -∗
    view_ready p K 0 -∗
    WPs Goto "#2" {{ view_blocks e a b, local_post a b (view_result q old K) }}.
  Proof.
    iIntros (Ha Hb) "#Hentries Ha Hb Hslot (%k & %size & Hmeta & Hnext)".
    data_jump. iPoseProof (read_view_size _ _ p k size Ha with "Hentries") as "#Hread".
    iApply (wps_view_slot _ _ _ _ _ _ _ _ _ _ _ Hb with "Hread [$Ha $Hmeta] Hb Hslot");
      [done|done|].
    iIntros "[Ha Hmeta] Hb Hslot". data_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_PyUnicode_UTF8 with "Hentries Hmeta") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[-> Hmeta]".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    rewrite /local_post /view_result. iFrame "Ha Hb". iExists k, size.
    iFrame. iSplit; first done. by iApply "Hnext".
  Qed.

  (* Both exceptional exits store -1 into a supplied size slot. The
     wrong-type branch calls PyErr_BadArgument before that write. *)
  Theorem wp_view_export e api p q old (ok : bool) K :
    fntbl_entry api (view_body e) -∗ view_checks e -∗
    (if ok then view_entries (ve_links e) else emp%I) -∗
    view_receiver p ok -∗ size_out q old None -∗
    (view_receiver p ok -∗ view_branch e p ok K) -∗
    WP call_pair api p q {{ view_result q old K }}.
  Proof.
    iIntros "Hfn Hchecks Hentries Hreceiver Hslot Hcase".
    iApply (wp_view_frame with "Hfn Hchecks Hreceiver Hslot").
    iIntros (a b Ha Hb) "Ha Hb Hreceiver Hslot".
    iSpecialize ("Hcase" with "Hreceiver"). destruct ok.
    - data_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hcase"). iIntros (v) "(%status & %Hv & Hready)".
      iApply wp_right_operand. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ status (-1)); [done|done|]. iNext.
      rewrite /view_ready. case_bool_decide.
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done. data_jump.
        by iApply (wps_view_failure _ _ _ _ _ _ _ false Ha Hb with "Ha Hb Hslot Hready").
      + iApply (wps_if _ _ _ _ _ _ _ 0); first done. data_jump.
        by iApply (wps_view_borrow _ _ _ _ _ _ _ Ha Hb with "Hentries Ha Hb Hslot Hready").
    - data_jump. wps_bind. iApply (wp_wand with "Hcase"). iIntros (v) "HK".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_view_failure _ _ _ _ _ _ _ true Ha Hb with "Ha Hb Hslot HK").
  Qed.
End Export.
