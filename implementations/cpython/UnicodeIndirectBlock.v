From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import UnicodeState UTF8ViewFields UnicodeMoveFrame
  UnicodeDropCache UnicodeDropCached UnicodeDropData UnicodeInplaceSlot UnicodeInplaceFields.
Require SnakeEyes.CPython.UTF8ViewCode.

Section Storage.
  Context `{!refinedcG Σ}.
  Implicit Types (state : iProp Σ).

  Definition ud_indirect_shell p n d cache state :=
    (uin_slot p d ∗ state ∗ view_cache p (uin_cache_ptr d cache) (uin_cache_size n cache))%I.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition ud_indirect_live p n d raw cache state :=
    uin_view token p n d raw cache state (token MemDomain d (length raw)).

  Definition ud_indirect_data p n d raw cache state :=
    (ud_indirect_shell p n d cache state ∗ owned_block token MemDomain d raw)%I.

  Lemma ud_indirect_state p n d raw cache state bits :
    state_access p bits state -∗
    state_access p bits (ud_indirect_data p n d raw cache state).
  Proof.
    iIntros "#Haccess !> [(Hslot & Hstate & Hmeta) Hdata]".
    iDestruct ("Haccess" with "Hstate") as "(%q & %v & %Hv & Hbyte & Hclose)".
    iExists q, v. iFrame. iSplit; first done. iIntros "Hbyte".
    iDestruct ("Hclose" with "Hbyte") as "Hstate". by iFrame.
  Qed.

  (* Release only a distinct cache. In particular an ASCII cache
     can point into the same data block that is still needed below. *)
  Lemma ud_indirect_cache e p n d raw cache state :
    fntbl_entry (um_cache e) UTF8ViewCode.impl__PyUnicode_UTF8 -∗
    free_api token MemDomain (um_free e) -∗
    ud_indirect_live p n d raw cache state -∗
    if uin_separate cache
      then ud_release_cache e p (ud_indirect_data p n d raw cache state)
      else ud_indirect_data p n d raw cache state.
  Proof.
    iIntros "Hget Hfree (Hslot & Hstate & Hmeta & Hdata & Hside)".
    destruct cache as [| |k size bytes]; try by iFrame.
    iDestruct "Hside" as "[_ Hcache]".
    iApply (ud_free_cache with "Hget Hfree Hmeta Hcache").
    iIntros "Hmeta". by iFrame.
  Qed.

  Lemma ud_indirect_release e p n d raw cache state :
    free_api token MemDomain (um_free e) -∗ ud_indirect_data p n d raw cache state -∗
    ud_release_data e p (ud_indirect_shell p n d cache state).
  Proof.
    iIntros "Hfree [(Hslot & Hstate & Hmeta) Hdata]".
    iAssert (loc_in_bounds d 0) as "#Hb".
    { iDestruct "Hdata" as "[_ Hdata]". by iApply heap_mapsto_loc_in_bounds_0. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[x Hx].
    have Hnz : d ≠ NULL_loc by intros ->.
    iExists d. iFrame "Hslot". iSplitR; first by iApply wp_if_precond_alloc.
    iIntros "Hslot". rewrite (bool_decide_eq_true_2 _ Hnz).
    iPoseProof (wp_free_block with "Hfree Hdata") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "_". by iFrame.
  Qed.
End Storage.
