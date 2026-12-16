From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import GCHeader GCReference IntegerCell BufferStorage UnicodeClass
  UnicodeRecord UnicodeExtent UnicodeMoveImage.

Local Open Scope Z_scope.

Section Header.
  Context `{!refinedcG Σ}.

  Definition um_header_cells p t c n :=
    (loc_in_bounds p (new_extent c) ∗ count_space p ∗ type_word p t ∗
      initialized_flags p c n ∗ byte_block (p +ₗ 33) 7 ∗
      if class_ascii c then emp else clear_cache p)%I.

  Lemma um_cache_pack p c :
    loc_in_bounds p (new_extent c) -∗ (if class_ascii c then emp else clear_cache p) -∗
    ∃ cache, ⌜um_cache_bytes c cache⌝ ∗ (p +ₗ 40) ↦ cache.
  Proof.
    iIntros "#Hb Hcache". rewrite /um_cache_bytes.
    destruct (class_ascii c) eqn:Ha.
    - iExists []. iSplit; first done. rewrite heap_mapsto_nil.
      iPoseProof (new_start_bound with "Hb") as "#Hstart".
      iEval (rewrite new_start_offset (proj1 (class_footprint c)) Ha) in "Hstart". done.
    - iDestruct "Hcache" as "[(_ & %v & %Hv & Hlen) [_ Hptr]]".
      iExists (v ++ val_of_loc NULL_loc). iSplit; first by iPureIntro; exists v.
      rewrite heap_mapsto_app (val_to_Z_length _ _ _ Hv) shift_loc_assoc. by iFrame.
  Qed.

  Lemma um_cache_unpack p c cache :
    has_layout_loc p void* -> um_cache_bytes c cache ->
    (p +ₗ 40) ↦ cache -∗ if class_ascii c then emp else clear_cache p.
  Proof.
    rewrite /um_cache_bytes. intros Hp. destruct (class_ascii c).
    - by iIntros (Hempty) "_".
    - iIntros ([v [Hv ->]]) "Hcache".
      iEval (rewrite heap_mapsto_app (val_to_Z_length _ _ _ Hv) shift_loc_assoc) in "Hcache".
      iDestruct "Hcache" as "[Hlen Hptr]". iSplitL "Hlen".
      + iSplit; first by iPureIntro; apply (unicode_word_offset p 40 Hp (ex_intro _ 5 eq_refl)).
        iExists v. by iFrame.
      + iSplit; first by iPureIntro; apply (unicode_word_offset p 48 Hp (ex_intro _ 6 eq_refl)).
        done.
  Qed.

  Lemma um_pack_header p t c n :
    um_header_cells p t c n -∗ ∃ h, ⌜um_header_image t c n h⌝ ∗ p ↦ h.
  Proof.
    iIntros "(#Hb & [_ Hcount] & (_ & _ & Htype) & (Hlen & Hhash & Hstate) & Hpad & Hcache)".
    iDestruct (um_cache_pack with "Hb Hcache") as (cache Hcache) "Hcache".
    iDestruct "Hcount" as (count Hcount _) "Hcount".
    iDestruct "Hlen" as "(_ & %size & %Hsize & Hlen)".
    iDestruct "Hhash" as "(_ & %hash & %Hhash & Hhash)".
    iDestruct "Hstate" as "(_ & %state & %Hstate & Hstate)".
    iDestruct "Hpad" as (pad Hpad) "Hpad".
    iExists (count ++ val_of_loc t ++ size ++ hash ++ state ++ pad ++ cache).
    iSplit.
    { iPureIntro. exists count, size, hash, state, pad, cache. done. }
    rewrite !heap_mapsto_app Hcount val_of_loc_n_length (val_to_Z_length _ _ _ Hsize)
      (val_to_Z_length _ _ _ Hhash) (val_to_Z_length _ _ _ Hstate) Hpad !shift_loc_assoc.
    by iFrame.
  Qed.

  Lemma um_unpack_header p t c n h :
    has_layout_loc p void* -> um_header_image t c n h ->
    p ↦ h -∗ um_header_cells p t c n.
  Proof.
    iIntros (Hp Himage) "Hraw".
    have Hlen := um_header_size _ _ _ _ Himage.
    iDestruct (heap_mapsto_loc_in_bounds with "Hraw") as "#Hb".
    iEval (rewrite Hlen) in "Hb".
    iAssert (loc_in_bounds p 16) as "#Hbase".
    { iApply (loc_in_bounds_shorten with "Hb").
      have H := new_extent_bytes c. rewrite (proj1 (class_footprint c)) in H.
      destruct (class_ascii c); lia. }
    destruct Himage as (count & size & hash & state & pad & cache &
      Hcount & Hsize & Hhash & Hstate & Hpad & Hcache & ->).
    iEval (rewrite !heap_mapsto_app Hcount val_of_loc_n_length (val_to_Z_length _ _ _ Hsize)
      (val_to_Z_length _ _ _ Hhash) (val_to_Z_length _ _ _ Hstate) Hpad !shift_loc_assoc) in "Hraw".
    iDestruct "Hraw" as "(Hcount & Htype & Hlen & Hhash & Hstate & Hpad & Hcache)".
    have H8 := unicode_word_offset p 8 Hp (ex_intro _ 1 eq_refl).
    have H16 := unicode_word_offset p 16 Hp (ex_intro _ 2 eq_refl).
    have H24 := unicode_word_offset p 24 Hp (ex_intro _ 3 eq_refl).
    have H32 := has_layout_loc_1 (p +ₗ 32) (it_layout u8) eq_refl.
    rewrite /um_header_cells /count_space /type_word /initialized_flags.
    iFrame "Hb Hbase Htype". iSplitL "Hcount"; first by iExists count; iFrame.
    iSplit; first done. iSplitL "Hlen Hhash Hstate".
    { iSplitL "Hlen"; first by iSplit; [done|iExists size; iFrame].
      iSplitL "Hhash"; first by iSplit; [done|iExists hash; iFrame].
      iSplit; first done. iExists state. by iFrame. }
    iSplitL "Hpad"; first by iExists pad; iFrame.
    by iApply (um_cache_unpack _ _ _ Hp Hcache with "Hcache").
  Qed.
End Header.
