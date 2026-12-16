From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Representation.
From SnakeEyes.CAPI Require Import CString Unary StatefulDecode.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIBuffer UTF8Frame
  UnicodeDecode UTF8Count UTF8Allocation UTF8Copy UTF8Scan UTF8Full.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.
  Implicit Types (K : Z -> iProp Σ) (S : loc -> iProp Σ).

  (* The accessor returns storage and a way to put the exact bytes back
     into the representation. This premise does not run the scanner. *)
  Definition scan_storage e p data u K :=
    (WP call_ptr (uw_data e) u {{ d,
      ∃ q old, ⌜d = val_of_loc q ∧ (word_aligned p -> word_aligned q) ∧
                length old = length data⌝ ∗
        q ↦ old ∗ (∀ k, scan_written q data old k -∗ K k) }})%I.

  Lemma scan_from_storage e copy p data u K :
    data ≠ [] -> character_count data ≤ max_int i64 ->
    scan_entries e copy p -∗ scan_limit p data -∗ byte_buffer p data -∗
    scan_storage e p data u K -∗
    ascii_calls e p (character_count data) u (prefix_result p data K).
  Proof.
    iIntros (Hne Hlen) "Hentries #Hlimit Hp Hdata".
    iApply (wp_wand with "Hdata"). iIntros (d) "Hstorage".
    iDestruct "Hstorage" as (q old [-> [Hq Hold]]) "[Hold Hclose]".
    iSplit; first by iPureIntro; eexists; apply val_to_of_loc.
    iPoseProof (wp_ascii_buffer _ _ _ _ _ _ Hne Hq Hlen Hold
      with "Hentries Hlimit Hp Hold") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hprefix".
    iDestruct "Hprefix" as (k Hk) "[Hp Hwritten]". iExists k.
    iFrame "Hp". iSplit; first done. by iApply ("Hclose" with "Hwritten").
  Qed.

  Definition ascii_content q data :=
    (∃ bs, ⌜byte_val <$> bs = data⌝ ∗ q ↦ scan_bytes bs)%I.

  Definition ascii_target e p data S u :=
    (WP call_ptr (uw_data e) u {{ d,
      ∃ q old, ⌜d = val_of_loc q ∧ (word_aligned p -> word_aligned q) ∧
                length old = length data⌝ ∗
        q ↦ old ∗ (ascii_content q data -∗ S u) }})%I.

  Lemma ascii_target_storage e p data S u :
    Forall ascii_range data -> ascii_target e p data S u -∗
    scan_storage e p data u (λ k, ⌜k = character_count data⌝ ∗ S u)%I.
  Proof.
    iIntros (Hall) "Htarget". iApply (wp_wand with "Htarget").
    iIntros (v) "Hstorage". iDestruct "Hstorage" as (q old Hq) "[Hold Hclose]".
    iExists q, old. iFrame "Hold". iSplit; first done.
    iIntros (k) "[%Hk Hbytes]". iDestruct "Hbytes" as (bs Hbs) "Hq".
    rewrite (leading_ascii_full _ Hall) in Hk Hbs.
    have Hlen : length bs = length old.
    { destruct Hq as [_ [_ Hold]]. by rewrite Hold -Hbs length_fmap. }
    iSplit; first done. iApply "Hclose". iExists bs. iSplit; first done.
    by rewrite Hlen drop_all app_nil_r.
  Qed.

  Theorem scan_copy_full e copy p data S u :
    data ≠ [] -> Forall ascii_range data -> character_count data ≤ max_int i64 ->
    scan_entries e copy p -∗ scan_limit p data -∗ ascii_target e p data S u -∗
    copy_full e p data S u.
  Proof.
    iIntros (Hne Hall Hlen) "Hentries #Hlimit Htarget Hp".
    iPoseProof (ascii_target_storage _ _ _ _ _ Hall with "Htarget") as "Hdata".
    iPoseProof (scan_from_storage _ _ _ _ _ _ Hne Hlen with "Hentries Hlimit Hp Hdata") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (d) "[$ Hrun]".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hprefix".
    iDestruct "Hprefix" as (k [Hv _]) "(Hp & %Heq & HS)". subst k. by iFrame.
  Qed.

  Corollary wp_utf8_scan_storage e copy api p iv errors out saved a b tl R S :
    val_to_Z iv i64 = Some (character_count (a :: b :: tl)) ->
    Forall ascii_range (a :: b :: tl) ->
    fntbl_entry api (utf8_body e) -∗ scan_entries e copy p -∗
    scan_limit p (a :: b :: tl) -∗ byte_buffer p (a :: b :: tl) -∗ count_slot out saved -∗
    WP new_ascii e iv {{ ascii_space R (ascii_target e p (a :: b :: tl) S) }} -∗
    WP utf8_core api p iv errors out {{ ascii_result p (a :: b :: tl) out saved R S }}.
  Proof.
    iIntros (Hi Hall) "#Hfn Hentries #Hlimit Hp Hslot Halloc".
    iApply (wp_utf8_many _ _ _ _ _ _ _ _ _ _ _ _ Hi with "Hfn Hp Hslot").
    iApply (wp_wand with "Halloc"). iIntros (v) "[Hfail|Hok]"; first by iLeft.
    iRight. iDestruct "Hok" as (u Hu) "[Htest Htarget]". iExists u.
    iFrame "Htest". iSplit; first done.
    have Hlen := proj2 (val_to_Z_in_range _ _ _ Hi).
    by iApply (scan_copy_full e copy p (a :: b :: tl) S u ltac:(done) Hall Hlen with "Hentries Hlimit Htarget").
  Qed.
End Storage.
