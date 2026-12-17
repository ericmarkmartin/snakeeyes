From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeFetch UCS4Input UCS4Widen UnicodeJoinProbe
  UnicodeScanWindow UnicodeScanRead.
Require SnakeEyes.CPython.UnicodeReadCode.

Local Open Scope Z_scope.

Section Native.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (s : text).

  (* A successful lookup selects a nonempty window even when no
     terminator is present. Closing the read restores all bytes. *)
  Lemma unit_window_loan d width s P i c :
    has_layout_loc d (it_layout (unit_type width)) ->
    0 ≤ i -> s !! Z.to_nat i = Some c -> c ∈ unit_type width ->
    us_window d width s P -∗ unit_loan P d width i c.
  Proof.
    iIntros (Hd Hi Hlookup Hfit) "Hwindow HP".
    iPoseProof (us_window_index _ _ _ _ _ _ Hlookup with "Hwindow") as "#Hone".
    iDestruct ("Hone" with "HP") as (q R _) "(Hunit & HR & Hclose)".
    have Haddr : source_at d width (Z.to_nat i) = unit_address d width i.
    { by rewrite /source_at Z2Nat.id. }
    rewrite /unit_loan -Haddr. iSplit; first by iPureIntro; apply source_at_alignment.
    iExists q, (i2v c (unit_type width)). iSplit.
    { iPureIntro. exact (val_to_of_Z _ _ _ _ (unit_encoded _ _ Hfit)). }
    iSplitL "Hunit"; first by iEval (rewrite /native_units /= app_nil_r) in "Hunit".
    iIntros "Hunit". iApply ("Hclose" with "[Hunit] HR"). by rewrite /native_units /= app_nil_r.
  Qed.

  Lemma read_native_fetch api kv d q width iv i c s :
    has_layout_loc d (it_layout (unit_type width)) ->
    val_to_Z kv i32 = Some (unit_kind width) -> val_to_Z iv i64 = Some i ->
    0 ≤ i -> s !! Z.to_nat i = Some c -> Forall (λ a, a ∈ unit_type width) s ->
    fntbl_entry api UnicodeReadCode.impl_PyUnicode_READ -∗
    uj_value (d ↦{q} native_units width s) (unicode_fetch api kv d iv) u32 c.
  Proof.
    iIntros (Hd Hkv Hiv Hi Hlookup Hvalid). iIntros "#Hentry !>" (Φ) "Hraw Hnext".
    have Hfit : c ∈ unit_type width.
    { rewrite Forall_forall in Hvalid. apply Hvalid. apply list_elem_of_lookup. by eexists. }
    have Hlen : 0 < character_count s.
    { apply lookup_lt_Some in Hlookup. rewrite /character_count. lia. }
    iPoseProof (wp_PyUnicode_READ_from _ _ _ _ _ _ _ _ Hkv Hiv
      with "Hentry [] Hraw") as "Hrun".
    { iApply (unit_window_loan _ _ _ _ _ _ Hd Hi Hlookup Hfit). by iApply us_window_span. }
    iApply (wp_wand with "Hrun"). iIntros (r) "[%Hr Hraw]". by iApply ("Hnext" with "[] Hraw").
  Qed.
End Native.
