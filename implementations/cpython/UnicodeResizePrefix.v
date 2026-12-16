From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import BufferStorage UnicodeClass UnicodeRecord UnicodeExtent
  UnicodeNewFrame UnicodeAllocator UnicodePayload UnicodeJoinSource UnicodeJoinText
  UnicodeCopyViews UnicodeCopyAt UnicodeCopyPair UnicodeCopyWriter.

Local Open Scope Z_scope.

Section Prefix.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Resizing to a larger count never licenses reading the new tail.
     Keep initialized units separate from the raw writable bytes. *)
  Definition ur_prefix new r c n s :=
    (⌜(length s ≤ n)%nat ∧ uj_fits c s⌝ ∗
      unicode_receipt token new r c (Z.of_nat n) ∗ initialized_record r c (Z.of_nat n) ∗
      new_start r c ↦ uj_units c s ∗
      byte_block (cc_cursor r c (length s)) (payload_bytes c (Z.of_nat (n - length s))))%I.

  Lemma ur_complete new r c n s :
    length s = n -> ur_prefix new r c n s -∗ uj_plain token new r c s.
  Proof.
    iIntros (Hn) "(%Hfit & Hticket & Hrecord & Hdata & _)".
    rewrite /uj_plain /character_count Hn. iFrame "Hticket Hrecord Hdata". iSplit.
    - by iPureIntro; split; [apply (uj_valid c)|]; apply Hfit.
    - iPureIntro. by rewrite uj_units_size /character_count Hn.
  Qed.

  Lemma ur_source_prefix p x s n :
    uj_text x s -> uj_source p x -∗
    ⌜ui_shape x⌝ ∗ cc_header p x ∗
      ui_payload p x ↦{ui_share x} uj_units (ui_class x) (take n s) ∗
      (cc_header p x -∗ ui_payload p x ↦{ui_share x} uj_units (ui_class x) (take n s) -∗
        uj_source p x).
  Proof.
    iIntros ([_ [_ Hbytes]]) "(%Hshape & Hlen & Hstate & Hfields & Hdata)".
    have Hsplit : ui_bytes x = uj_units (ui_class x) (take n s) ++ uj_units (ui_class x) (drop n s).
    { by rewrite -uj_units_app take_drop. }
    iEval (rewrite Hsplit heap_mapsto_app) in "Hdata".
    iDestruct "Hdata" as "[Ha Hb]". iFrame "Ha Hstate Hfields". iSplit; first done.
    iIntros "[Hstate Hfields] Ha". rewrite /uj_source Hsplit heap_mapsto_app. by iFrame.
  Qed.

  Lemma ur_prefix_space new r c n s :
    (length s ≤ n)%nat -> uj_fits c s ->
    new_owner token new r c (Z.of_nat n) -∗
    ∃ old, ⌜length old = length (uj_units c s)⌝ ∗ initialized_record r c (Z.of_nat n) ∗
      cc_cursor r c 0 ↦ old ∗
      (initialized_record r c (Z.of_nat n) -∗ cc_cursor r c 0 ↦ uj_units c s -∗
        ur_prefix new r c n s).
  Proof.
    iIntros (Hn Hfit) "Howner".
    iDestruct (unicode_owner_contents with "Howner") as (old) "(Hticket & Hrecord & %Hold & Hbytes)".
    set k := length (uj_units c s).
    have Hk : k = payload_bytes c (Z.of_nat (length s)) by apply uj_units_size.
    have Htotal : length old = (k + payload_bytes c (Z.of_nat (n - length s)))%nat.
    { rewrite Hold Hk -uj_payload_sum. f_equal. lia. }
    have Hsplit : old = take k old ++ drop k old by rewrite take_drop.
    have Hlo : length (take k old) = k by rewrite length_take; lia.
    have Hhi : length (drop k old) = payload_bytes c (Z.of_nat (n - length s)).
    { rewrite length_drop. lia. }
    have Hzero : cc_cursor r c 0 = new_start r c.
    { by rewrite cc_payload_offset /payload_bytes Nat2Z.inj_0 Z.mul_0_r shift_loc_0. }
    iAssert (new_start r c ↦ (take k old ++ drop k old))%I with "[Hbytes]" as "Hbytes".
    { rewrite take_drop. done. }
    iEval (rewrite heap_mapsto_app Hlo) in "Hbytes". iDestruct "Hbytes" as "[Ha Hb]".
    iExists (take k old). rewrite Hzero. iFrame "Hrecord Ha". iSplit; first done.
    iIntros "Hrecord Ha". iFrame "Hticket Hrecord Ha". iSplit; first done.
    rewrite cc_payload_offset -Hk. iExists (drop k old). by iFrame.
  Qed.
End Prefix.
