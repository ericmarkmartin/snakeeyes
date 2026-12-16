From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Indexed Unary.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell GCHeader Increment CountWord
  SequenceCheck UnicodeAllocation UnicodeModifiable UnicodeResizeGuard UnicodeResizeWorker
  UnicodeResizeValid UnicodeResizeOwned UnicodeSubtypeSource UnicodeSubtypeCheck.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ}.

  Definition us_private p t c s data hash :=
    (low_count p 1 ∗ upper_half p ∗ type_word p t ∗
      integer_field (p +ₗ 24) i64 hash ∗ us_text p c s data)%I.

  (* A failed copy restores all fields. After publication, the last
     release may inspect or even replace the new value in the slot. *)
  Theorem wp_client_resize_subtype_from client api e m pv p nv n t flags baseflags c s data hash
      (F : iProp Σ) (K : loc -> iProp Σ) (Φ : val -> iProp Σ) :
    val_to_Z nv i64 = Some n -> 0 < n -> character_count s ≠ n ->
    feature flags (1 ≪ 28) = true -> t.2 ≠ (mo_base m).2 ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api e -∗
    modify_entries m (ur_modifiable e) -∗
    pointer_word pv p -∗ us_private p t c s data hash -∗ us_types m t flags baseflags -∗
    (∀ z, ⌜val_to_Z z i64 = Some n⌝ -∗ us_text p c s data -∗
      WP call_index (ur_copy e) p z {{ v, us_text p c s data ∗ unicode_space F K v }}) -∗
    ((pointer_word pv p -∗ us_private p t c s data hash -∗ us_types m t flags baseflags -∗
        F -∗ Φ (i2v (-1) i32)) ∧
      (∀ r, ⌜r ≠ NULL_loc⌝ -∗ pointer_word pv r -∗ us_private p t c s data hash -∗
        us_types m t flags baseflags -∗ K r -∗
        WP call_ptr (ur_dec e) p {{ _, Φ (i2v 0 i32) }})) -∗
    WP call_index client pv nv {{ Φ }}.
  Proof.
    iIntros (Hv Hn Hchanged Hflags Hne)
      "Hclient Hcode Hmod Hslot (Hlo & Hhi & Hty & Hhash & %Hfit & (Hdata & Hstate) & Hlen & Hraw)
        [Hflags Hbase] Hcopy Hnext".
    iAssert (loc_in_bounds p 40) as "#Hb".
    { iDestruct "Hdata" as "[#Hb _]". by iApply (loc_in_bounds_shorten with "Hb"); lia. }
    iApply (wp_client_resize_owned _ _ _ _ _ _ _ _ _ _ _ Hv Hflags ltac:(lia)
      with "Hclient Hcode Hslot Hty Hflags Hb Hlen").
    iIntros "Hslot Hty Hflags Hlen".
    rewrite bool_decide_eq_false_2; last done.
    rewrite /ur_changed bool_decide_eq_false_2; last lia.
    iExists (us_unique p t c hash ∗ us_types m t flags baseflags)%I, false.
    iSplitL "Hmod"; first by iApply (us_modify _ _ _ _ _ _ _ _ Hne with "Hmod").
    iSplitL "Hlo Hhi Hhash Hstate Hty Hflags Hbase"; first by iFrame "Hb ∗".
    iIntros "[(Hlo & Hhi & [_ Hhash] & Hstate & Hty) Htypes]" (z Hz).
    iApply (wp_wand with "(Hcopy [] [$Hdata $Hstate $Hlen $Hraw])"); [done|done|].
    iIntros (v) "[Htext [[Hnull HF]|(%r & [-> %Hnz] & Hpre & HK)]]".
    - iLeft. iFrame "Hnull". iDestruct "Hnext" as "[Hbad _]".
      by iApply ("Hbad" with "Hslot [$Hlo $Hhi $Hty $Hhash $Htext] Htypes HF").
    - iRight. iExists r. iFrame "Hpre". iSplit; first done.
      iExists p. iFrame "Hslot". iIntros "Hslot". iDestruct "Hnext" as "[_ Hok]".
      by iApply ("Hok" with "[] Hslot [$Hlo $Hhi $Hty $Hhash $Htext] Htypes HK").
  Qed.
End Client.
