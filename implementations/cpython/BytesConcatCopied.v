From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Forward.
From SnakeEyes.CPython Require Import ReserveCells Increment CountWord ReleaseCode Release
  ByteArrayConcatFrame ByteArrayConcatLength BytesConcatFrame BytesConcatGuard
  BytesConcatShared BytesConcatDispatch BytesConcat.
Require SnakeEyes.CPython.TupleNewCode.
From SnakeEyes.Examples.StringMutation Require Import Code.

Local Open Scope Z_scope.

Section Copied.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma bc_counted_replace e pv Φ old p dealloc check :
    fntbl_entry (bc_dec e) (ReleaseCode.impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗ pointer_word pv old -∗
    (pointer_word pv p -∗ can_release dealloc old (Φ VOID)) -∗
    bc_replace e pv Φ (val_of_loc p).
  Proof.
    iIntros "Hdec Hcheck Hslot Hdrop". iExists old, p. iSplit; first done. iFrame.
    iIntros "Hslot". by iApply (release_nonnull with "Hdec Hcheck (Hdrop Hslot)").
  Qed.

  Definition bc_copied e pv p q Φ :=
    (pointer_word pv p -∗ ∀ s, ac_unused (ac_va s) -∗ ac_unused (ac_vb s) -∗
      bc_protocol e s p q (bc_replace e pv Φ))%I.

  Theorem wp_PyBytes_Concat_copied api e pv p q n R exact Φ :
    (n ≠ 1 ∨ exact = false) ->
    fntbl_entry api (bc_body e) -∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    bc_if_unique e p n R exact -∗ fntbl_entry (bc_concat e) (bc_copy_body e) -∗
    pointer_word pv p -∗ loc_in_bounds q 0 -∗ low_count p n -∗ upper_half p -∗ R -∗
    (low_count p n -∗ upper_half p -∗ R -∗ bc_copied e pv p q Φ) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros (Hpath) "Hfn Hcount Htest Hcopy Hp Hq Hlo Hhi HR Hnext".
    iApply (wp_PyBytes_Concat_shared _ _ _ _ _ _ _ _ _ Hpath
      with "Hfn Hcount Htest Hp Hq Hlo Hhi HR").
    iIntros "Hlo Hhi HR Hp". by iApply (wp_bytes_concat with "Hcopy (Hnext Hlo Hhi HR Hp)").
  Qed.

  Theorem wp_client_concat_copied client api e pv p q n R exact (Q : iProp Σ) :
    (n ≠ 1 ∨ exact = false) ->
    fntbl_entry client (impl_client_concat api) -∗
    fntbl_entry api (bc_body e) -∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    bc_if_unique e p n R exact -∗ fntbl_entry (bc_concat e) (bc_copy_body e) -∗
    pointer_word pv p -∗ loc_in_bounds q 0 -∗ low_count p n -∗ upper_half p -∗ R -∗
    (low_count p n -∗ upper_half p -∗ R -∗ bc_copied e pv p q (λ _, Q)) -∗
    WP call_pair client pv q {{ _, Q }}.
  Proof.
    iIntros (Hpath) "Hclient Hfn Hcount Htest Hcopy Hp Hq Hlo Hhi HR Hnext".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    by iApply (wp_PyBytes_Concat_copied _ _ _ _ _ _ _ _ _ Hpath
      with "Hfn Hcount Htest Hcopy Hp Hq Hlo Hhi HR Hnext").
  Qed.
End Copied.
