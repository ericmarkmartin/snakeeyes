From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import BufferStorage MemoryGC Increment Immortal CountWord
  GCReference GCHeader InitVar ObjectBlank BytesNewRow BytesReallocPrefix.

Local Open Scope Z_scope.

Section Pack.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition br_block p t xs :=
    (∃ raw, ⌜br_bytes t xs (length xs) raw⌝ ∗
      owned_block (aligned_ticket token) ObjectDomain p raw)%I.

  (* Reallocating the bytes object consumes its allocation ticket and
     the entire old block. Nothing pointing into the old storage can be
     kept across this step. The old hash is deliberately unrestricted. *)
  Lemma br_pack p t xs :
    bytes_ticket token p (length xs) -∗ type_word p t -∗
    low_count p 1 -∗ upper_half p -∗ size_word p (Z.of_nat (length xs)) -∗
    (p +ₗ 24) ↦|it_layout i64| -∗ (p +ₗ 32) ↦ xs -∗
    bytes_end p (length xs) ↦|it_layout u8| -∗ br_block p t xs.
  Proof.
    iIntros "(%Ha & _ & Htok) (_ & _ & Htype) Hlo Hhi Hsize Hhash Hdata Hz".
    iDestruct (join_count with "Hlo Hhi") as (q Hq) "[Hfull _]".
    destruct Hq as [Hsat| ->]; first by discriminate.
    iDestruct (close_count_space with "Hfull") as "[_ Hcount]".
    iDestruct (close_size_space with "Hsize") as "[_ Hsize]".
    iDestruct "Hcount" as (lo Hl _) "Hcount".
    iDestruct "Hsize" as (sz Hs _) "Hsize".
    iDestruct "Hhash" as (h Hh _) "Hhash".
    iDestruct "Hz" as (last Hz _) "Hz".
    change (length lo = 8%nat) in Hl. change (length sz = 8%nat) in Hs.
    change (length h = 8%nat) in Hh. change (length last = 1%nat) in Hz.
    have Ht : length (val_of_loc t) = 8%nat by apply val_of_loc_n_length.
    set raw := (lo ++ val_of_loc t ++ sz ++ h ++ xs ++ last)%list.
    have Hlen : length raw = bytes_extent (length xs).
    { rewrite /raw !length_app /bytes_extent. lia. }
    iExists raw. iSplit.
    { iPureIntro. split; first done. split; first done. by exists lo, sz, h, last. }
    rewrite /owned_block /aligned_ticket Hlen. iFrame "Htok". iSplit; first done.
    rewrite /raw !heap_mapsto_app Hl Ht Hs Hh !shift_loc_assoc /bytes_end shift_loc_assoc.
    by iFrame.
  Qed.
End Pack.
