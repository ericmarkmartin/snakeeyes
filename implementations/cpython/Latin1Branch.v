From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells ASCIIMask BufferStorage BytesWriterArea
  Latin1Bytes Latin1Frame Latin1Expression Latin1Read Latin1Write.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition latin_after p bytes := p +ₗ Z.of_nat (length (bytes : list byte)).

Lemma latin_after_app p first rest :
  latin_after p (first ++ rest) = latin_after (latin_after p first) rest.
Proof. by rewrite /latin_after length_app Nat2Z.inj_add shift_loc_assoc. Qed.

Section Branch.
  Context `{!refinedcG Σ}.

  Lemma prepend_latin p n b bytes :
    (length (latin_char b) ≤ n)%nat -> p ↦ scan_bytes (latin_char b) -∗
    writer_filled (latin_after p (latin_char b)) (n - length (latin_char b)) bytes -∗
    writer_filled p n (latin_char b ++ bytes).
  Proof.
    rewrite /latin_char. destruct (bool_decide (byte_val b < 128)).
    - destruct n as [|n]; first by simpl; lia. iIntros (_) "Hb Hrest".
      iApply (writer_cons with "Hb"). rewrite Nat.sub_1_r. done.
    - destruct n as [|[|n]]; try by simpl; lia.
      iIntros (_) "Hb Hrest".
      iEval (rewrite /scan_bytes !fmap_cons (heap_mapsto_cons _ _ [_])) in "Hb".
      iDestruct "Hb" as "[Hfirst Hsecond]".
      iApply (writer_cons with "Hfirst"). iApply (writer_cons with "Hsecond").
      rewrite shift_loc_assoc. change (length [latin_lead b; latin_tail b]) with 2%nat.
      replace (S (S n) - 2)%nat with n by lia. done.
  Qed.

  Lemma wps_latin_write e w f p n b Φ :
    (length (latin_char b) ≤ n)%nat ->
    pointer_word (lf_cursor f) p -∗ lf_previous f ↦|void*| -∗
    latin_loaded (lf_char f) b -∗ byte_block p n -∗
    (pointer_word (lf_cursor f) (latin_after p (latin_char b)) -∗
      lf_previous f ↦|void*| -∗ lf_char f ↦|it_layout u32| -∗
      p ↦ scan_bytes (latin_char b) -∗
      byte_block (latin_after p (latin_char b)) (n - length (latin_char b)) -∗
      WPs Goto "#3" {{ latin_blocks e w f, Φ }}) -∗
    WPs Goto (latin_case b) {{ latin_blocks e w f, Φ }}.
  Proof.
    rewrite /latin_case /latin_char.
    destruct (bool_decide (byte_val b < 128)); iIntros (Hroom) "Hcursor Hprev Hload Hroom Hnext".
    - destruct n as [|n]; first by simpl in Hroom; lia. latin_jump.
      iApply (wps_latin_emit SingleOctet with "Hcursor Hprev Hload Hroom").
      iIntros "Hcursor Hprev [%Hk Hk] Hb Hroom".
      iPoseProof (forget_int _ _ _ _ Hk (val_to_of_Z _ _ _ _ (latin_u32 b)) with "Hk") as "Hk".
      latin_jump. latin_jump. rewrite Nat.sub_0_r.
      by iApply ("Hnext" with "Hcursor Hprev Hk Hb Hroom").
    - destruct n as [|[|n]]; try by simpl in Hroom; lia.
      latin_jump. iApply (wps_latin_emit LeadingOctet with "Hcursor Hprev Hload Hroom").
      iIntros "Hcursor Hprev Hload Hlead Hroom".
      iApply (wps_latin_emit TrailingOctet with "Hcursor Hprev Hload Hroom").
      iIntros "Hcursor Hprev [%Hk Hk] Htail Hroom".
      iPoseProof (forget_int _ _ _ _ Hk (val_to_of_Z _ _ _ _ (latin_u32 b)) with "Hk") as "Hk".
      latin_jump. latin_jump. rewrite Nat.sub_0_r !shift_loc_assoc.
      iApply ("Hnext" with "Hcursor Hprev Hk [Hlead Htail] Hroom").
      rewrite (heap_mapsto_cons _ _ [_]). by iFrame.
  Qed.
End Branch.
