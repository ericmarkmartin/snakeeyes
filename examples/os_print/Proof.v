From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringFormat OSPrint.
From SnakeEyes.CAPI Require Import Forward Ternary Stack AsciiConversion Memory OSPrint.
Require SnakeEyes.CAPI.VaList.
From SnakeEyes.Examples.OSPrint Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W : Type}.
  Variable platform : formatter W.
  Variable state : W -> iProp Σ.

  Lemma wp_print client api :
    fntbl_entry client (impl_client_print api) -∗
    print_api platform state api -∗ print_api platform state client.
  Proof.
    iIntros "#Hfn #Hapi !>" (dst count p q args capacity fmt pat arg w (Hv & Hcap & Hfmt))
      "Hdst Hp Hq Hargs Hw".
    iPoseProof ("Hapi" $! dst count p q args capacity fmt pat arg w
      with "[] Hdst Hp Hq Hargs Hw") as "H"; first done.
    iApply (wp_forward [("target", PtrOp); ("count", IntOp size_t);
      ("format", PtrOp); ("value", PtrOp)] client api
      [val_of_loc dst; count; val_of_loc p.1; val_of_loc q.1] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_vprint project client api :
    fntbl_entry client (impl_client_vprint api) -∗
    vprint_api platform state project api -∗ vprint_api platform state project client.
  Proof.
    iIntros "#Hfn #Hapi !>" (dst count p q args capacity fmt pat arg w (Hv & Hcap & Hfmt))
      "Hdst Hp Hq Hargs Hw".
    iPoseProof ("Hapi" $! dst count p q args capacity fmt pat arg w
      with "[] Hdst Hp Hq Hargs Hw") as "H"; first done.
    iApply (wp_forward [("target", PtrOp); ("count", IntOp size_t);
      ("format", PtrOp); ("values", PtrOp)] client api
      [val_of_loc dst; count; val_of_loc p.1; val_of_loc args] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  (* The client ignores the C status. Even on failure the read is
     in bounds and returns zero, and the whole block is recoverable. *)
  Lemma wp_terminated client api dst p q fmt pat arg w :
    parse fmt = Some pat ->
    fntbl_entry client (impl_client_terminated api) -∗ print_api platform state api -∗
    space dst 7 -∗ name p fmt -∗ name q arg -∗ state w -∗
    WP call_three client dst (val_of_loc p.1) q.1 {{ v, ⌜val_to_Z v u8 = Some 0⌝ ∗
      ∃ code, result platform state dst 7 p q fmt pat arg w code }}.
  Proof.
    iIntros (Hfmt) "Hfn Hapi Hdst Hp Hq Hw".
    iPoseProof (OSPrint.wp_print platform state api dst (i2v 8 size_t) p q 7 fmt pat arg w
      eq_refl ltac:(done) Hfmt with "Hapi Hdst Hp Hq Hw") as "H".
    iApply (wp_three _ PtrOp with "Hfn"); first apply val_of_loc_n_length.
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    rewrite /three_env /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_cast_int _ _ (i2v 8 size_t) 8); [done|done|]. iNext.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (code Hcode) "(Hp & Hq & _ & H)".
    iDestruct "H" as (contents after Hprint) "[Hstored Hw]".
    iDestruct (last_byte with "Hstored") as "[Hlast Hclose]".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hlast") as "#Hbounds".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply (wp_ptr_offset _ _ dst _ i32 7 (it_layout u8) with "Hbounds"); [apply val_to_of_loc|done|].
    iNext. iApply (wp_deref with "Hlast"); [by right|apply val_to_of_loc|by apply has_layout_loc_1|done|].
    iNext. iIntros (st) "Hlast".
    have Hz : val_to_Z [zero_byte] u8 = Some 0 by done.
    rewrite (mem_cast_id_int _ _ _ Hz). iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iSplitL "Hc"; first by iApply (forget_pointer with "Hc").
    iSplit; first done. iExists code. iFrame "Hp Hq". iSplitR; first done.
    iExists contents, after. iFrame "Hw". iSplit; first done. by iApply "Hclose".
  Qed.
End Clients.
