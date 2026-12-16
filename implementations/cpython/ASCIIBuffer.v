From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Representation.
From SnakeEyes.CAPI Require Import CString.
From SnakeEyes.CPython Require Import ASCIIScanCode ASCIIMask ASCIIPrefix
  ASCIIMemory ASCIIScan UTF8Frame UTF8Copy UTF8Scan.

Local Open Scope Z_scope.

Fixpoint leading_ascii (data : text) :=
  match data with
  | [] => []
  | b :: tl => if decide (b < 128) then b :: leading_ascii tl else []
  end.

Lemma leading_ascii_bytes bs :
  byte_val <$> scan_prefix bs = leading_ascii (byte_val <$> bs).
Proof.
  induction bs as [|b bs IH]; first done.
  rewrite fmap_cons. cbn [scan_prefix leading_ascii]. case_decide; last done.
  by rewrite fmap_cons IH.
Qed.

Lemma leading_ascii_full data : Forall ascii_range data -> leading_ascii data = data.
Proof.
  induction 1; first done. cbn [leading_ascii]. rewrite decide_True; last apply H. by rewrite IHForall.
Qed.

Lemma scanned_text bs : scanned bs = character_count (leading_ascii (byte_val <$> bs)).
Proof. by rewrite /character_count -leading_ascii_bytes length_fmap. Qed.

Section Buffers.
  Context `{!refinedcG Σ}.

  Definition scan_limit p data :=
    (□ ∀ bs, ⌜byte_val <$> bs = data⌝ -∗ scan_guards p bs)%I.

  Lemma scan_padded p data :
    loc_in_bounds p (length data + 8)%nat -∗ scan_limit p data.
  Proof.
    iIntros "#Hb !>" (bs <-). rewrite length_fmap. by iApply (padded_scan with "Hb").
  Qed.

  Lemma scan_bounded p data (n : nat) :
    8 * ((p.2 + character_count (leading_ascii data)) / 8 + 1) ≤ p.2 + Z.of_nat n ->
    loc_in_bounds p n -∗ scan_limit p data.
  Proof.
    iIntros (Hbound) "#Hb !>". iIntros (bs Hdata). iApply (block_scan with "Hb").
    by rewrite scanned_text Hdata.
  Qed.

  (* For a string with only its NUL as padding, a full ASCII prefix
     ending one byte before the next aligned address is sufficient. *)
  Lemma scan_terminated p data :
    (p.2 + character_count data) mod 8 = 7 ->
    cstring p data -∗ scan_limit p data.
  Proof.
    iIntros (Hmod) "(%bs & %Hdata & Hp)". destruct Hdata as [_ [<- _]].
    iDestruct (heap_mapsto_loc_in_bounds with "Hp") as "#Hb".
    iApply (scan_bounded with "Hb").
    have Hle : character_count (leading_ascii (byte_val <$> bs)) ≤
               character_count (byte_val <$> bs).
    { rewrite -scanned_text /character_count length_fmap. apply (scanned_bound bs). }
    have Hq := Z.div_le_mono _ _ 8 ltac:(lia)
      (proj1 (Z.add_le_mono_l _ _ p.2) Hle).
    rewrite length_fmap length_app /=. unfold character_count in *. rewrite length_fmap in Hmod Hq.
    lia.
  Qed.

  Definition scan_entries e copy p :=
    (fntbl_entry (uw_ascii e) (impl_ascii_decode copy) ∗ scan_library copy p)%I.

  Definition scan_written q data old k :=
    (⌜k = character_count (leading_ascii data)⌝ ∗
      ∃ bs, ⌜byte_val <$> bs = leading_ascii data⌝ ∗
      q ↦ (scan_bytes bs ++ drop (length bs) old))%I.

  Theorem wp_ascii_buffer e copy p q data old :
    data ≠ [] -> (word_aligned p -> word_aligned q) ->
    character_count data ≤ max_int i64 -> length old = length data ->
    scan_entries e copy p -∗ scan_limit p data -∗ byte_buffer p data -∗ q ↦ old -∗
    WP ascii_call e p (character_count data) (val_of_loc q) {{
      prefix_result p data (scan_written q data old) }}.
  Proof.
    iIntros (Hne Hq Hlen Hold) "[#Hfn Hcopy] #Hlimit (%bs & %Hbs & Hp) Hold".
    destruct Hbs as [Hnz <-].
    have Hbytes : bs ≠ [] by intros ->; done.
    have Hsz : character_count (byte_val <$> bs) = scan_size bs.
    { by rewrite /character_count length_fmap. }
    rewrite Hsz in Hlen. rewrite length_fmap in Hold.
    iPoseProof ("Hlimit" $! bs with "[//]") as "#Hguard".
    rewrite /ascii_call Hsz.
    iPoseProof (wp_ascii_decode _ _ _ _ _ _ Hbytes Hq Hlen Hold
      with "Hfn Hcopy Hguard Hp Hold") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hp & Hout)".
    iExists (scanned bs). iSplit.
    - iPureIntro. rewrite Hsz. by split; last apply scanned_bound.
    - iSplitL "Hp".
      + iExists bs. by iFrame.
      + iSplit; first by iPureIntro; apply scanned_text.
        iExists (scan_prefix bs). iFrame. by iPureIntro; apply leading_ascii_bytes.
  Qed.
End Buffers.
