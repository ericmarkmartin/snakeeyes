From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Memory ObjectInit.
From SnakeEyes.CPython Require Import InitVar InitStorage MemoryGC UnicodeExtent
  ByteArrayExports ByteArrayDropBlocks.

Local Open Scope Z_scope.

Section Raw.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition array_grant p :=
    (⌜has_layout_loc p void*⌝ ∗ token ObjectDomain p 56 ∗
      blank_header p None ∗ array_unused p ∗
      (p +ₗ 32) ↦|void*| ∗ array_exports p 0)%I.

  (* The additional hypothesis is confined to bytes 48 through 55.
     All other words of the uninitialized object may contain arbitrary
     bytes. CPython reads this last signed word on partial cleanup. *)
  Lemma open_array_grant p data :
    length data = 56%nat -> val_to_Z (drop 48 data) i64 = Some 0 ->
    owned_block (aligned_ticket token) ObjectDomain p data -∗ array_grant p.
  Proof.
    iIntros (Hlen Hzero) "Hraw".
    iAssert (⌜has_layout_loc p void*⌝)%I as %Hp.
    { by iDestruct "Hraw" as "[[$ _] _]". }
    iAssert (loc_in_bounds p 56) as "#Hbound".
    { iDestruct "Hraw" as "[_ Hdata]". rewrite -Hlen. by iApply heap_mapsto_loc_in_bounds. }
    iAssert (loc_in_bounds p 24) as "#Hs".
    { iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iDestruct (open_instance token p None data ltac:(rewrite Hlen; change (16 ≤ 56)%nat; lia)
      with "Hraw") as "[Hheader [Hticket Hpayload]]".
    iEval (rewrite /payload length_drop Hlen) in "Hticket".
    iEval (rewrite /payload) in "Hpayload".
    iDestruct (split_word _ (drop 16 data) ltac:(rewrite length_drop Hlen; lia)
      (unicode_word_offset p 16 Hp (ex_intro _ 2 eq_refl))
      with "Hpayload") as "[Hsize Hpayload]".
    iEval (rewrite shift_loc_assoc drop_drop) in "Hpayload".
    iDestruct (split_word _ (drop 24 data) ltac:(rewrite length_drop Hlen; lia)
      (unicode_word_offset p 24 Hp (ex_intro _ 3 eq_refl))
      with "Hpayload") as "[Halloc Hpayload]".
    iEval (rewrite shift_loc_assoc drop_drop) in "Hpayload".
    iDestruct (split_word _ (drop 32 data) ltac:(rewrite length_drop Hlen; lia)
      (unicode_word_offset p 32 Hp (ex_intro _ 4 eq_refl))
      with "Hpayload") as "[Hdata Hpayload]".
    iEval (rewrite shift_loc_assoc drop_drop) in "Hpayload".
    iDestruct (split_word _ (drop 40 data) ltac:(rewrite length_drop Hlen; lia)
      (unicode_word_offset p 40 Hp (ex_intro _ 5 eq_refl))
      with "Hpayload") as "[Hstart Hexports]".
    iEval (rewrite shift_loc_assoc drop_drop) in "Hexports".
    iSplit; first done. iFrame "Hticket Hheader Hs Hsize Halloc Hstart Hdata Hbound".
    iSplit; first by iPureIntro; apply unicode_word_offset; [done|exists 6].
    iExists (drop 48 data). by iFrame.
  Qed.
End Raw.
