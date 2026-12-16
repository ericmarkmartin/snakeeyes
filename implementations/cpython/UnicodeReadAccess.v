From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import UnicodeData UnicodeUnit UnicodeReadFrame
  UnicodeReadBounds UnicodeReadHit.

Local Open Scope Z_scope.

Section Access.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  (* The failure branch never needs a data pointer or a code unit.
     A hit exposes just one element, independently of the representation
     chosen for the rest of the immutable array. *)
  Definition char_access e links p s i R :=
    (char_shape p s ∗
      match at_index s i with
      | None => char_shape p s -∗ R
      | Some c => ∃ path width,
          char_entries e links path ∗ char_location p path width ∗
          code_unit (data_pointer p path) width i c ∗
          (char_shape p s -∗ char_location p path width -∗
            code_unit (data_pointer p path) width i c -∗ R)
      end)%I.

  Definition char_result e s i R Φ :=
    match at_index s i with
    | None => (R -∗ WP char_read_error e {{ _, Φ read_sentinel }})%I
    | Some c => (∀ v, ⌜val_to_Z v u32 = Some c⌝ -∗ R -∗ Φ v)%I
    end.

  Theorem wp_PyUnicode_ReadChar e links api p iv i s R Φ :
    val_to_Z iv i64 = Some i ->
    fntbl_entry api (char_read_body e) -∗ char_checks e -∗
    char_access e links p s i R -∗ char_result e s i R Φ -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hchecks [Hshape Haccess] Hnext".
    rewrite /char_result. destruct (at_index s i) as [c|] eqn:Hread.
    - iDestruct "Haccess" as (path width) "(Hentries & Hloc & Hunit & Hclose)".
      iPoseProof (wp_char_hit _ _ _ _ _ _ _ _ _ _ Hi Hread
        with "Hfn Hchecks Hshape Hentries Hloc Hunit") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hshape & Hloc & Hunit)".
      by iApply ("Hnext" with "[] (Hclose Hshape Hloc Hunit)").
    - iApply (wp_char_miss _ _ _ _ _ _ _ Hi Hread with "Hfn Hchecks Hshape").
      iIntros "Hshape". by iApply ("Hnext" with "(Haccess Hshape)").
  Qed.

  Definition unit_array base width (s : text) :=
    ([∗ list] j ↦ c ∈ s, code_unit base width (Z.of_nat j) c)%I.

  Definition char_row p path width s :=
    (char_shape p s ∗ char_location p path width ∗
      unit_array (data_pointer p path) width s)%I.

  Lemma unit_array_at base width s i c :
    at_index s i = Some c ->
    unit_array base width s -∗ code_unit base width i c ∗
      (code_unit base width i c -∗ unit_array base width s).
  Proof.
    iIntros (Hi) "Hunits".
    rewrite /at_index in Hi. destruct (i <? 0) eqn:Htest; first done.
    apply Z.ltb_ge in Htest.
    have Hlookup : s !! (Z.to_nat i) = Some c.
    { clear -Hi. revert Hi. generalize (Z.to_nat i).
      induction s; intros [|j]; simpl; try done. by apply IHs. }
    iDestruct (big_sepL_lookup_acc (λ j c, code_unit base width (Z.of_nat j) c)%I
      _ _ _ Hlookup with "Hunits") as "Hread".
    by rewrite Z2Nat.id.
  Qed.

  Lemma char_row_access e links p path width s i :
    char_entries e links path -∗ char_row p path width s -∗
    char_access e links p s i (char_row p path width s).
  Proof.
    iIntros "Hentries (Hshape & Hloc & Hunits)".
    rewrite /char_access. iFrame "Hshape".
    destruct (at_index s i) as [c|] eqn:Hread.
    - iDestruct (unit_array_at _ _ _ _ _ Hread with "Hunits") as "[Hunit Hclose]".
      iExists path, width. iFrame "Hentries Hloc Hunit".
      iIntros "Hshape Hloc Hunit". iFrame "Hshape Hloc". by iApply "Hclose".
    - iIntros "Hshape". by iFrame.
  Qed.
End Access.
