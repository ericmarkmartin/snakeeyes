From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import BufferStorage MemoryGC Increment CountWord IntegerCell
  GCReference GCHeader UnicodeUnit UnicodeClass UnicodeRecord UnicodeExtent UnicodePartition
  UnicodeNewFrame UnicodePayload UnicodeJoinText UnicodeCopyViews UnicodeCopyAt UnicodeCopyPair UnicodeCopyWriter
  UnicodeResizePrefix UnicodeMoveFields UnicodeMoveImage UnicodeMoveHeader UnicodeMovePack.

Local Open Scope Z_scope.

Lemma um_remainder_end p c n k :
  (k ≤ n)%nat ->
  cc_cursor p c k +ₗ Z.of_nat (payload_bytes c (Z.of_nat (n - k))) = new_end p c (Z.of_nat n).
Proof.
  intros Hk. rewrite cc_payload_offset shift_loc_assoc -Nat2Z.inj_add -uj_payload_sum.
  replace (k + (n - k))%nat with n by lia.
  rewrite payload_length; last lia. by rewrite /new_end unit_offset.
Qed.

Section Output.
  Context `{!refinedcG Σ}.

  Lemma um_remainder p c n s rest :
    has_layout_loc p void* -> (length s ≤ n)%nat ->
    length rest = (payload_bytes c (Z.of_nat (n - length s)) +
                   ly_size (it_layout (unit_type (class_width c))))%nat ->
    new_start p c ↦ (uj_units c s ++ rest) -∗
    new_start p c ↦ uj_units c s ∗
      byte_block (cc_cursor p c (length s)) (payload_bytes c (Z.of_nat (n - length s))) ∗
      new_end p c (Z.of_nat n) ↦|it_layout (unit_type (class_width c))|.
  Proof.
    iIntros (Hp Hn Hlen) "Hdata".
    rewrite heap_mapsto_app uj_units_size /character_count -cc_payload_offset.
    iDestruct "Hdata" as "[Hhead Hrest]". iFrame "Hhead".
    set k := payload_bytes c (Z.of_nat (n - length s)).
    iAssert (byte_block (cc_cursor p c (length s)) (length rest)) with "[Hrest]" as "Hrest".
    { iExists rest. by iFrame. }
    have Hk : (k ≤ length rest)%nat by lia.
    iEval (rewrite (split_block _ _ _ Hk) (um_remainder_end _ _ _ _ Hn)) in "Hrest".
    replace (length rest - k)%nat with (ly_size (it_layout (unit_type (class_width c)))) by lia.
    by rewrite (aligned_block _ _ (new_end_aligned _ _ _ Hp)).
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition um_moved p new c n s :=
    (count_space p ∗ um_pending p c (Z.of_nat n) ∗
      (low_count p 1 -∗ upper_half p -∗ initialized_record p c (Z.of_nat n) -∗
        ur_prefix token new p c n s))%I.

  Lemma um_unpack p new c n s h raw :
    um_header_image (nu_type new) c (character_count s) h -> uj_fits c s ->
    resized (max_int i64) (Some (h ++ um_terminated c s)) (allocation_size c (Z.of_nat n)) raw ->
    owned_block (aligned_ticket token) ObjectDomain p raw -∗ um_moved p new c n (take n s).
  Proof.
    iIntros (Himage Hfits Hresize) "Hraw".
    have [rest [Hafter Hrest]] := um_preserved _ _ _ _ _ (um_header_size _ _ _ _ Himage) Hresize.
    have Hlen : length raw = record_bytes c (Z.of_nat n).
    { apply Nat2Z.inj. by rewrite (proj1 (proj2 Hresize)) record_length; last lia. }
    subst raw.
    iDestruct (um_open_raw token _ _ _ _ _ _ Himage with "Hraw") as
      "(%Ha & Htoken & (#Hb & Hcount & Ht & (Hlen & Hhash & Hstate) & Hpad & Hcache) & Hdata)".
    iEval (rewrite Hlen) in "Htoken".
    have Htake : (length (take n s) ≤ n)%nat by rewrite length_take; lia.
    iDestruct (um_remainder _ _ _ _ _ Ha Htake Hrest with "Hdata") as "(Hdata & Htail & Hz)".
    iDestruct (forget_integer with "Hlen") as "Hlen". iFrame "Hcount".
    iSplitL "Hlen Hhash Hstate Hz Hcache"; first by iFrame "Hb Hlen Hhash Hstate Hz Hcache".
    iIntros "Hlo Hhi Hrecord". iFrame "Hrecord Hdata Htail".
    iSplit; first by iPureIntro; split; [done|apply Forall_take].
    by iFrame.
  Qed.
End Output.
