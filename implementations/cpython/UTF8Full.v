From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import CString StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeDecode UTF8Frame UTF8Count UTF8Single
  UTF8Allocation UTF8Copy UTF8Scan UTF8Finish.

Local Open Scope Z_scope.

Section Full.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (S : loc -> iProp Σ).

  Definition copy_full e p data S u :=
    (byte_buffer p data -∗
       ascii_calls e p (character_count data) u
        (λ v, ⌜val_to_Z v i64 = Some (character_count data)⌝ ∗ byte_buffer p data ∗ S u))%I.

  Definition ascii_result p data out saved R S v :=
    (byte_buffer p data ∗
      (⌜v = val_of_loc NULL_loc⌝ ∗ count_slot out saved ∗ R ∨
       ∃ u, ⌜v = val_of_loc u ∧ u ≠ NULL_loc⌝ ∗
         count_post out saved (full_count saved (character_count data)) ∗ S u))%I.

  Lemma scan_full e p data S u :
    copy_full e p data S u -∗ byte_buffer p data -∗
    ascii_calls e p (character_count data) u
      (prefix_result p data (λ k, ⌜k = character_count data⌝ ∗ S u)%I).
  Proof.
    iIntros "Hcopy Hp". iApply (wp_wand with "(Hcopy Hp)"). iIntros (d) "[$ Hrun]".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hp & HS)".
    iExists (character_count data). iFrame. iPureIntro. rewrite /character_count in Hv *.
    repeat split; try done; lia.
  Qed.

  (* The allocation and copy services are used once. Only a successful
     allocation gives the copy service access to the caller's input.
     The result distinguishes an unwritten failure from a full success. *)
  Theorem wp_utf8_full_copy e api p iv errors out saved data R S :
    val_to_Z iv i64 = Some (character_count data) ->
    data ≠ [] -> (∀ b, data = [b] -> 128 ≤ b) ->
    fntbl_entry api (utf8_body e) -∗ byte_buffer p data -∗ count_slot out saved -∗
    WP new_ascii e iv {{ ascii_space R (copy_full e p data S) }} -∗
    WP utf8_core api p iv errors out {{ ascii_result p data out saved R S }}.
  Proof.
    iIntros (Hi Hne Hlong) "Hfn Hp Hslot Halloc".
    iApply (wp_utf8_uncached _ _ _ _ _ _ _ _ Hi Hne Hlong with "Hfn Hp").
    iIntros (f Hl) "Ha Hlocals Hp".
    iDestruct (buffer_limit with "Hp") as "#Hend".
    iApply (wps_utf8_allocate _ _ _ _ _ _
      (λ u, byte_buffer p data ∗ count_slot out saved ∗ copy_full e p data S u)%I _ Hl Hi
      with "Hend Ha Hlocals [Halloc Hp Hslot]").
    - iApply (wp_wand with "Halloc"). iIntros (v) "[[%Hv HR]|Hok]".
      + iLeft. iSplit; first done. iFrame "Hp". iLeft. by iFrame.
      + iRight. iDestruct "Hok" as (u Hu) "[Htest Hcopy]". iExists u. by iFrame.
    - iIntros (u Hnz) "Ha Hmem (Hp & Hslot & Hcopy)".
      iPoseProof (scan_full with "Hcopy Hp") as "Hrun".
      iApply (wps_utf8_scan _ _ _ _ _ _ _ _ _ Hl Hne with "Ha Hmem Hrun").
      iIntros (k _) "Ha Hmem Hp [%Heq HS]". subst k. rewrite decide_True; last done.
      iApply (wps_utf8_full _ _ _ _ _ _ _ _ _ Hl Hi with "Ha Hmem Hslot").
      iIntros "Hslot". iFrame "Hp". iRight. iExists u. by iFrame.
  Qed.

  Corollary wp_utf8_many e api p iv errors out saved a b tail R S :
    val_to_Z iv i64 = Some (character_count (a :: b :: tail)) ->
    fntbl_entry api (utf8_body e) -∗ byte_buffer p (a :: b :: tail) -∗ count_slot out saved -∗
    WP new_ascii e iv {{ ascii_space R (copy_full e p (a :: b :: tail) S) }} -∗
    WP utf8_core api p iv errors out {{ ascii_result p (a :: b :: tail) out saved R S }}.
  Proof. intros Hi. by apply wp_utf8_full_copy. Qed.

  Corollary wp_utf8_no_memory e api p iv errors out saved data R :
    val_to_Z iv i64 = Some (character_count data) ->
    data ≠ [] -> (∀ b, data = [b] -> 128 ≤ b) ->
    fntbl_entry api (utf8_body e) -∗ byte_buffer p data -∗ count_slot out saved -∗
    WP new_ascii e iv {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ R }} -∗
    WP utf8_core api p iv errors out {{ v,
      ⌜v = val_of_loc NULL_loc⌝ ∗ byte_buffer p data ∗ count_slot out saved ∗ R }}.
  Proof.
    iIntros (Hi Hne Hlong) "Hfn Hp Hslot Halloc".
    iPoseProof (wp_utf8_full_copy e api p iv errors out saved data R (λ _, False)%I
      Hi Hne Hlong with "Hfn Hp Hslot [Halloc]") as "Hrun".
    { iApply (wp_wand with "Halloc"). iIntros (v) "Hret". by iLeft. }
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ [($ & $ & $)|Hok]]".
    iDestruct "Hok" as (u) "(_ & _ & [])".
  Qed.
End Full.
