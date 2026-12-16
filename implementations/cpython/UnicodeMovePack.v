From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import BufferStorage MemoryGC Increment Immortal CountWord
  GCReference GCHeader ObjectBlank UnicodeUnit UnicodeClass UnicodeRecord UnicodeExtent
  UnicodeMemory UnicodeNewFrame UnicodePayload UnicodeJoinText UnicodeCopyWriter
  UnicodeMoveImage UnicodeMoveHeader.

Local Open Scope Z_scope.

Lemma um_last p c s :
  new_start p c +ₗ Z.of_nat (length (uj_units c s)) = new_end p c (character_count s).
Proof.
  rewrite uj_units_size payload_length; last by unfold character_count; lia.
  by rewrite /new_end unit_offset.
Qed.

Section Packing.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition um_packed p new c s :=
    (∃ h, ⌜um_header_image (nu_type new) c (character_count s) h ∧ uj_fits c s⌝ ∗
      owned_block (aligned_ticket token) ObjectDomain p (h ++ um_terminated c s))%I.

  (* Either a unique object before reallocation or a zero-count
     object at destructor entry can return the same exact allocation. *)
  Definition um_counted p t c s n :=
    (full_count p n 1 ∗ type_word p t ∗ ⌜has_layout_loc p void*⌝ ∗
      token ObjectDomain p (record_bytes c (character_count s)) ∗ byte_block (p +ₗ 33) 7 ∗
      initialized_record p c (character_count s) ∗ new_start p c ↦ uj_units c s)%I.

  Lemma um_pack_cells p t c s n :
    um_counted p t c s n -∗
    ∃ h, ⌜um_header_image t c (character_count s) h⌝ ∗
      owned_block (aligned_ticket token) ObjectDomain p (h ++ um_terminated c s).
  Proof.
    iIntros "(Hfull & Ht & %Ha & Htoken & Hpad & (#Hb & Hflags & [(_ & Hz) Hcache]) & Hdata)".
    iDestruct (close_count_space with "Hfull") as "Hcount".
    iDestruct (um_pack_header p t c (character_count s)
      with "[$Hb $Hcount $Ht $Hflags $Hpad $Hcache]") as (h Himage) "Hhead".
    have Hh := um_header_size _ _ _ _ Himage.
    iExists h. iSplit; first done.
    rewrite /owned_block /aligned_ticket (um_record_size _ _ _ Hh).
    iFrame "Htoken". iSplit; first done.
    rewrite /um_terminated !heap_mapsto_app Hh new_extent_bytes -new_start_offset um_last.
    by iFrame.
  Qed.

  (* PyObject_Realloc requires the complete physical block,
     including the padding and the original terminator. *)
  Lemma um_pack p new c s :
    uj_plain token new p c s -∗ um_packed p new c s.
  Proof.
    iIntros "([_ %Hfits] & (Ht & Hlo & Hhi & %Ha & Htoken & Hpad) & Hrecord & _ & Hdata)".
    iDestruct (join_count with "Hlo Hhi") as (q Hq) "[Hfull _]".
    destruct Hq as [Hsat| ->]; first by discriminate.
    iDestruct (um_pack_cells p (nu_type new) c s 1 with
      "[$Hfull $Ht $Htoken $Hpad $Hrecord $Hdata]") as (h Himage) "Hraw"; first done.
    iExists h. by iFrame.
  Qed.

  Lemma um_open_raw p t c n h data :
    um_header_image t c n h ->
    owned_block (aligned_ticket token) ObjectDomain p (h ++ data) -∗
    ⌜has_layout_loc p void*⌝ ∗ token ObjectDomain p (length (h ++ data)) ∗
      um_header_cells p t c n ∗ new_start p c ↦ data.
  Proof.
    iIntros (Himage) "[[%Ha Htoken] Hraw]".
    iEval (rewrite heap_mapsto_app (um_header_size _ _ _ _ Himage)
      new_extent_bytes -new_start_offset) in "Hraw".
    iDestruct "Hraw" as "[Hhead Hdata]". iFrame "Htoken Hdata". iSplit; first done.
    by iApply (um_unpack_header _ _ _ _ _ Ha Himage with "Hhead").
  Qed.

  (* On failure the allocator returns the same block. Its existing
     terminator and character bytes survive resetting the count. *)
  Lemma um_intact p new c s :
    um_packed p new c s -∗ count_space p ∗
      (low_count p 1 -∗ upper_half p -∗ uj_plain token new p c s).
  Proof.
    iIntros "(%h & [%Himage %Hfits] & Hraw)".
    iDestruct (um_open_raw _ _ _ _ _ _ Himage with "Hraw") as
      "(%Ha & Htoken & (#Hb & Hcount & Ht & Hflags & Hpad & Hcache) & Hdata)".
    iEval (rewrite (um_record_size _ _ _ (um_header_size _ _ _ _ Himage))) in "Htoken".
    iEval (rewrite /um_terminated heap_mapsto_app um_last) in "Hdata".
    iDestruct "Hdata" as "[Hdata Hz]". iFrame "Hcount". iIntros "Hlo Hhi".
    iSplit; first by iPureIntro; split; [apply (uj_valid c)|].
    rewrite /unicode_record /unicode_receipt /initialized_record /initialized_trailer /canonical_zero.
    iFrame "Hlo Hhi Ht Htoken Hpad Hb Hflags Hcache Hdata Hz".
    iSplit; first done. iSplit; first by iPureIntro; apply new_end_aligned.
    iPureIntro. apply uj_units_size.
  Qed.
End Packing.
