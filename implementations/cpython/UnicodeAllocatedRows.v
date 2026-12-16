From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck FeatureSizes Payload
  Increment CountWord GCHeader ReservePool IntegerCell BufferStorage UnicodeUnit UnicodeClass
  UnicodeState UnicodeHeader UnicodeRecord UnicodeExtent UnicodeMemory UnicodeNewFrame UnicodeAllocator
  UnicodeReadBounds UnicodeRows UnicodeInline CharData.

Local Open Scope Z_scope.

Lemma storage_wide_width n :
  256 ≤ n -> class_ascii (storage_for n) = false ∧
    class_width (storage_for n) = wide_width n.
Proof. intros Hn. rewrite /storage_for /wide_width. repeat case_decide; done || lia. Qed.

Section Rows.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The read contracts package their own permission shares. Keep
     another share of the type descriptor for future lookups. *)
  Lemma share_unicode_flags t flags :
    type_flags t flags -∗ type_flags t flags ∗ type_flags t flags.
  Proof.
    iIntros "(#Hb & %Hlayout & %q & %v & %Hv & [Hleft Hright])".
    iSplitL "Hleft"; iFrame "Hb"; iSplit; try done;
      iExists (q/2)%Qp, v; by iFrame.
  Qed.

  Definition new_receipt e p c n :=
    (⌜has_layout_loc p void*⌝ ∗ object_type p (nu_type e) ∗ low_count p 1 ∗ upper_half p ∗
      integer_field (p +ₗ 24) i64 (-1) ∗ initialized_trailer p c n ∗
      token ObjectDomain p (record_bytes c n) ∗ byte_block (p +ₗ 33) 7)%I.

  Lemma new_owner_row e p c data flags :
    feature flags (1 ≪ 28) = true ->
    type_flags (nu_type e) flags -∗ new_owner token e p c (character_count data) -∗
    type_flags (nu_type e) flags ∗ new_receipt e p c (character_count data) ∗
      char_shape p data ∗ compact_header p (class_kind c) (class_ascii c) ∗
      new_payload p c (character_count data).
  Proof.
    iIntros (Hflags) "Hflags (Ht & Href & Hhi & (#Hb & (Hlen & Hhash & Hstate) & Htail) &
      %Hp & Hticket & Hpad & Hpayload)".
    iDestruct (share_unicode_flags with "Hflags") as "[$ Hflags]".
    iDestruct (type_word_borrow with "Ht") as "Ht".
    iDestruct (share_error_type with "Ht") as "[Ht Htag]".
    iSplitL "Ht Href Hhi Hhash Htail Hticket Hpad"; first by iFrame.
    iFrame "Hpayload". iSplitL "Htag Hflags Hlen".
    - iSplitL "Htag Hflags".
      + iExists (nu_type e), flags. by iFrame.
      + iDestruct "Hlen" as "(%Hl & %v & %Hv & Hv)".
        iSplitR.
        { iApply (loc_in_bounds_shorten with "Hb").
          have H := new_extent_bytes c. rewrite (proj1 (class_footprint c)) in H.
          change (40 ≤ new_extent c)%nat. destruct (class_ascii c); lia. }
        iSplit; first done. iExists 1%Qp, v. by iFrame.
    - iDestruct "Hstate" as "(_ & %v & %Hv & Hv)".
      iApply (compact_header_from_byte p 0 _ _ false); [done|by destruct c|].
      iExists 1%Qp, v. by iFrame.
  Qed.

  Lemma new_owner_ascii e p data flags :
    feature flags (1 ≪ 28) = true ->
    type_flags (nu_type e) flags -∗ new_owner token e p CompactASCII (character_count data) -∗
    type_flags (nu_type e) flags ∗ new_receipt e p CompactASCII (character_count data) ∗
      fresh_ascii data p.
  Proof.
    iIntros (Hflags) "Hflags Howner".
    iDestruct (new_owner_row _ _ _ _ _ Hflags with "Hflags Howner")
      as "($ & Hreceipt & Hshape & Hheader & Hbytes)".
    iAssert (⌜has_layout_loc p void*⌝)%I as %Hp.
    { by iDestruct "Hreceipt" as "[$ _]". }
    iFrame "Hreceipt". iDestruct "Hbytes" as (old Hold) "Hbytes".
    iExists old. iFrame. iPureIntro. split; first by apply unicode_word_alignment.
    rewrite Hold. apply Nat2Z.inj. rewrite payload_length; last by rewrite /character_count; lia.
    by rewrite /character_count Z.mul_1_l.
  Qed.

  Lemma new_owner_wide e p n flags :
    256 ≤ n -> feature flags (1 ≪ 28) = true ->
    type_flags (nu_type e) flags -∗ new_owner token e p (storage_for n) 1 -∗
    type_flags (nu_type e) flags ∗ new_receipt e p (storage_for n) 1 ∗ fresh_wide n p.
  Proof.
    iIntros (Hn Hflags) "Hflags Howner".
    iDestruct (new_owner_row _ _ _ [n] _ Hflags with "Hflags Howner")
      as "($ & Hreceipt & Hshape & Hheader & Hbytes)".
    iAssert (⌜has_layout_loc p void*⌝)%I as %Hp.
    { by iDestruct "Hreceipt" as "[$ _]". }
    iFrame "Hreceipt Hshape".
    have [Hasc Hwidth] := storage_wide_width n Hn.
    iEval (rewrite /class_kind Hwidth wide_kind Hasc) in "Hheader".
    iFrame "Hheader".
    have Halign := new_end_aligned p (storage_for n) 0 Hp.
    rewrite /new_end /unit_address offset_loc_0 /new_start Hasc Hwidth wide_type in Halign.
    iDestruct "Hbytes" as (old Hold) "Hbytes".
    iEval (rewrite /new_start Hasc) in "Hbytes".
    iExists old. iFrame. iSplit; last done.
    iPureIntro. rewrite /has_layout_val Hold -wide_type -Hwidth.
    apply Nat2Z.inj. rewrite payload_length; last done.
    change (class_kind (storage_for n) * 1 =
      Z.of_nat (ly_size (it_layout (unit_type (class_width (storage_for n)))))).
    rewrite Z.mul_1_r. by destruct (storage_for n).
  Qed.
End Rows.
