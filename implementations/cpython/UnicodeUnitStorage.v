From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass UnicodeRecord UnicodeData
  UnicodePayload UnicodeAllocator UnicodeJoinText UnicodeCopyWriter FromWideClass FromWideRoom
  UnicodeSpanStorage UnicodeSpanReserve UnicodeUnitPeak UnicodeUnitFrame UnicodeUnitRoute
  UnicodeUnitNarrow UnicodeUnitBranch UnicodeUnitFill UnicodeUnitAllocate.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R : iProp Σ) (s : text).

  Lemma uu_write_fresh e links new c p s R :
    uj_fits c s ->
    data_entries (uu_data e) links (CompactData (class_ascii c)) -∗
    new_owner token new p c (character_count s) -∗
    (uj_plain token new p c s -∗ R) -∗ uu_write e p (class_width c) s R.
  Proof.
    iIntros (Hfits) "Hdata (Ht & Hcount & Hhi & Hrecord & %Hp & Hticket & Hpad & Hroom) Hnext".
    iPoseProof (read_initialized_data _ _ p _ (character_count s) with "Hdata") as "#Hread".
    iExists (initialized_record p c (character_count s)), (new_start p c).
    iFrame "Hread Hrecord". iSplitL "Hroom"; first by rewrite -new_payload_room.
    iIntros "Hrecord Hbytes". iApply ("Hnext" with "[-]").
    iSplit; first by iPureIntro; split; [apply (uj_valid c)|].
    iFrame "Ht Hcount Hhi Hrecord Hticket Hpad Hbytes".
    iPureIntro. split; first done. apply uj_units_size.
  Qed.

  Lemma uu_fill_fresh e width links new p s R :
    uu_native width s ->
    uk_writes (uu_copy e) (uu_data e) links (fw_class s) -∗
    new_owner token new p (fw_class s) (character_count s) -∗
    (uj_plain token new p (fw_class s) s -∗ R) -∗ uu_fill e width p s R.
  Proof.
    iIntros (Hvalid) "Hwrite Howner Hnext".
    have Hfits := uu_class_fits _ (proj1 Hvalid).
    have Hroute := uu_destination _ _ (uu_limit_fits _ _ Hvalid).
    rewrite /uu_fill. destruct (uu_route_for width (fw_class s)) as [route|].
    - destruct Hroute as [_ ->]. iDestruct "Hwrite" as "[_ Hdata]".
      by iApply (uu_write_fresh _ _ _ _ _ _ _ Hfits with "Hdata Howner Hnext").
    - rewrite Hroute. by iApply (uk_copy_fresh token _ _ _ _ _ _ _ _ Hfits
        with "Hwrite Howner Hnext").
  Qed.

  Lemma uu_fresh e width new links s Φ :
    uu_native width s ->
    uk_writes (uu_copy e) (uu_data e) links (fw_class s) -∗
    uk_make token (uu_new e) new s (fw_class s) Φ -∗ uu_request e width s Φ.
  Proof.
    iIntros (Hvalid) "Hwrite (%R & %K & Hmake & Hpublish)".
    iExists R, (uk_space token new s (fw_class s) K). iFrame "Hmake". iSplit.
    - by iDestruct "Hpublish" as "[$ _]".
    - iDestruct "Hpublish" as "[_ Hpublish]". iIntros (p) "(_ & Howner & HK)".
      iApply (uu_fill_fresh _ _ _ _ _ _ _ Hvalid with "Hwrite Howner").
      iIntros "Htext". by iApply ("Hpublish" with "Htext HK").
  Qed.
End Storage.
