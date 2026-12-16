From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import UnicodeExtent BufferStorage MemoryGC
  GCHeader GCReference InitVar BytesNewRow BytesNewMemory BytesReallocInit BytesReallocPrefix.

Local Open Scope Z_scope.

Section Unpack.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The readable prefix has its original bytes and provenance. On
     growth, the suffix can be written before publishing the object. *)
  Definition br_payload q xs (n : nat) :=
    ((q +ₗ 32) ↦ xs ∗ byte_block (q +ₗ 32 +ₗ Z.of_nat (length xs)) (n - length xs))%I.

  Definition br_moved q t xs n :=
    (bytes_ticket token q n ∗ type_word q t ∗ count_space q ∗
      br_fields q n ∗ br_payload q xs n)%I.

  Lemma br_tail q xs n rest :
    (length xs ≤ n)%nat -> length rest = (n - length xs + 1)%nat ->
    (q +ₗ 32) ↦ xs -∗ (q +ₗ 32 +ₗ Z.of_nat (length xs)) ↦ rest -∗
    br_payload q xs n ∗ bytes_end q n ↦|it_layout u8|.
  Proof.
    iIntros (Hxs Hr) "Hxs Hr". iFrame "Hxs".
    iAssert (byte_block (q +ₗ 32 +ₗ Z.of_nat (length xs)) (n - length xs + 1)) with "[Hr]" as "Hr".
    { iExists rest. by iFrame. }
    have Hle : (n - length xs ≤ n - length xs + 1)%nat by lia.
    iEval (rewrite (split_block _ _ _ Hle)) in "Hr".
    iDestruct "Hr" as "[Hs Hz]". iFrame "Hs".
    rewrite block_layout /bytes_end. iSplit; first by iPureIntro; apply has_layout_loc_1.
    have Heq : (length xs + (n - length xs))%nat = n by lia.
    have Hone : (n - length xs + 1 - (n - length xs))%nat = 1%nat by lia.
    iEval (rewrite shift_loc_assoc -Nat2Z.inj_add Heq Hone) in "Hz".
    done.
  Qed.

  Lemma br_unpack q t xs n raw :
    br_bytes t xs n raw -> bytes_bounds token n -∗
    owned_block (aligned_ticket token) ObjectDomain q raw -∗ br_moved q t xs n.
  Proof.
    iIntros ([Hlen [Hxs (lo & sz & h & rest & Hl & Hs & Hh & ->)]]) "Hbounds Hmem".
    have Ht : length (val_of_loc t) = 8%nat by apply val_of_loc_n_length.
    have Hr : length rest = (n - length xs + 1)%nat.
    { rewrite !length_app /bytes_extent in Hlen. lia. }
    iAssert (loc_in_bounds q 40) as "#Hb".
    { iApply (bytes_raw_bounds with "Hbounds"). iExists _. by iFrame. }
    iDestruct "Hmem" as "[[%Ha Htok] Hraw]".
    iEval (rewrite Hlen) in "Htok".
    iEval (rewrite !heap_mapsto_app Hl Ht Hs Hh !shift_loc_assoc) in "Hraw".
    have Hrest : q +ₗ 32 +ₗ Z.of_nat (length xs) = q +ₗ (32 + Z.of_nat (length xs)) by rewrite shift_loc_assoc.
    iEval (rewrite -Hrest) in "Hraw".
    iDestruct "Hraw" as "(Hcount & Htype & Hsize & Hhash & Hdata & Hr)".
    iDestruct (br_tail q xs n rest Hxs Hr with "Hdata Hr") as "[Hpayload Hz]".
    have H8 := unicode_word_offset q 8 Ha (ex_intro _ 1 eq_refl).
    have H16 := unicode_word_offset q 16 Ha (ex_intro _ 2 eq_refl).
    have H24 := unicode_word_offset q 24 Ha (ex_intro _ 3 eq_refl).
    iAssert (loc_in_bounds q 16) as "#Hb16"; [iApply (loc_in_bounds_shorten with "Hb"); lia|].
    iAssert (loc_in_bounds q 24) as "#Hb24"; [iApply (loc_in_bounds_shorten with "Hb"); lia|].
    rewrite /br_moved /bytes_ticket /type_word /count_space /br_fields /size_space.
    iFrame "Hpayload Hz Htok Htype Hb Hb16 Hb24". iSplit; first done. iSplit; first done.
    iSplitL "Hcount"; first by iExists lo; iFrame.
    iSplitL "Hsize"; [iExists sz|iExists h]; by iFrame.
  Qed.
End Unpack.
