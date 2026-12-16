From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text StringMutation.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck FeatureSizes Payload
  Increment CountWord GCHeader ReservePool IntegerCell BufferStorage UnicodeUnit UnicodeClass
  UnicodeState UnicodeHeader UnicodeRecord UnicodeExtent UnicodeMemory UnicodeNewFrame UnicodeAllocator
  UnicodeReadBounds UnicodeReadAccess UnicodeRows UnicodeData UnicodeAllocatedRows
  UnicodeWriteChecks UnicodeModifiable UnicodeWriteGuard UnicodeCells UnicodeBlank UnicodeMutable.

Local Open Scope Z_scope.

Section Private.
  Context `{!refinedcG Σ}.

  Definition published_header p t flags :=
    (type_flags t flags ∗ object_type p t ∗ low_count p 1 ∗ upper_half p ∗
      unicode_hash p (-1))%I.

  (* Publication requires every unit. Give the read row a share of
     the type word and flags, and retain the count and hash field. *)
  Lemma publish_mutable p t c flags (data : text) :
    mutable_text p t c flags (map Some data) -∗
    published_header p t flags ∗ char_row p (CompactData (class_ascii c)) (class_width c) data.
  Proof.
    iIntros "(%Hflags & ((Href & Hhi & Hhash & Hstate & Htype) & Hflags & Hlen) & Hcells)".
    iDestruct (share_error_type with "Htype") as "[Ht Htype]".
    iDestruct (share_unicode_flags with "Hflags") as "[Hf Hflags]".
    iSplitL "Ht Hf Href Hhi Hhash"; first by iFrame.
    iSplitL "Htype Hflags Hlen".
    { iSplitL "Htype Hflags"; first by iExists t, flags; iFrame.
      by iEval (rewrite length_map) in "Hlen". }
    iAssert (loc_in_bounds (new_start p c) 0) as "#Hstart".
    { by iDestruct "Hcells" as "[$ _]". }
    iSplitL "Hstate"; last by iApply (unicode_cells_publish with "Hcells").
    iApply (compact_location with "[Hstate] Hstart").
    iApply (compact_header_from_byte p 0 _ _ false); [done|by destruct c|done].
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition private_shell p c n :=
    (⌜has_layout_loc p void*⌝ ∗ initialized_trailer p c n ∗
      token ObjectDomain p (record_bytes c n) ∗ byte_block (p +ₗ 33) 7)%I.

  Theorem new_owner_private e p c n flags :
    0 ≤ n -> feature flags (1 ≪ 28) = true ->
    type_flags (nu_type e) flags -∗ new_owner token e p c n -∗
    private_shell p c n ∗ mutable_text p (nu_type e) c flags (replicate (Z.to_nat n) None).
  Proof.
    iIntros (Hn Hflags) "Hflags (Ht & Href & Hhi & (#Hb & (Hlen & Hhash & Hstate) & Htail) &
      %Hp & Hticket & Hpad & Hpayload)".
    iSplitL "Htail Hticket Hpad"; first by iFrame.
    rewrite /mutable_text length_replicate Z2Nat.id; last done.
    iSplit; first done. iSplitR "Hpayload"; last by iApply (blank_cells with "Hpayload").
    iDestruct (type_word_borrow with "Ht") as "Ht".
    iAssert (loc_in_bounds p 40) as "#Hbound".
    { iApply (loc_in_bounds_shorten with "Hb").
      have H := new_extent_bytes c. rewrite (proj1 (class_footprint c)) in H.
      destruct (class_ascii c); lia. }
    iFrame "Href Hhi Ht Hflags".
    iDestruct "Hlen" as "(%Hl & %vl & %Hvl & Hl)".
    iDestruct "Hhash" as "(%Hh & %vh & %Hvh & Hh)".
    iDestruct "Hstate" as "(_ & %vs & %Hvs & Hs)".
    iSplitL "Hh Hs".
    - iSplitL "Hh"; last by iExists 1%Qp, vs; iFrame.
      iFrame "Hbound". iSplit; first done. iExists 1%Qp, vh. by iFrame.
    - iFrame "Hbound". iSplit; first done. iExists 1%Qp, vl. by iFrame.
  Qed.
End Private.
