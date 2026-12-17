From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeUnit UCS4Input UnicodeJoinText
  UnicodeKindFrame UnicodeUnitPeak UnicodeBytePeak UnicodeUnitFrame UnicodeUnitApi
  UnicodeScanClass UnicodeScanFrame UnicodeWidePeak.
Require SnakeEyes.CPython.UnicodeUnitsCode.

Local Open Scope Z_scope.

Definition us_scanner width :=
  match width with
  | ByteWidth => UnicodeUnitsCode.impl_ucs1lib_find_max_char
  | ShortWidth => us_body Scan16
  | LongWidth => us_body Scan32
  end.

Section Checked.
  Context `{!refinedcG Σ}.

  Definition us_checks api width d q s :=
    (⌜1 < character_count s⌝ -∗
      match width with
      | ByteWidth => ∀ bs, ⌜byte_val <$> bs = s⌝ -∗ ub_checked api d q bs
      | _ => fntbl_entry api (us_scanner width)
      end)%I.

  Lemma us_measured e width d q s :
    uu_native width s -> has_layout_loc d (it_layout (unit_type width)) ->
    us_checks (uu_max e) width d q s -∗ uu_measurement e width d q s.
  Proof.
    iIntros (Hvalid Hd) "Hchecks". iIntros (Hn) "Hraw".
    iSpecialize ("Hchecks" with "[]"); first done.
    destruct width.
    - have Hne : s ≠ [] by intros ->; change (1 < 0) in Hn; lia.
      by iApply (wp_uu_byte_scan _ _ _ _ Hvalid Hne with "Hchecks Hraw").
    - by iApply (wp_us_scan Scan16 _ _ _ s ltac:(lia) Hvalid Hd with "Hchecks Hraw").
    - by iApply (wp_us_scan Scan32 _ _ _ s ltac:(lia) Hvalid Hd with "Hchecks Hraw").
  Qed.

  Context {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : text_model W O E.
  Variable inner : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Theorem wp_uu_checked_input api e c ch links new rt d q s w :
    uj_fits c s -> has_layout_loc d (it_layout (unit_type (class_width c))) ->
    uu_entries api e (class_width c) ch links rt -∗ uu_services token model inner owned e ch new rt -∗
    us_checks (uu_max e) (class_width c) d q s -∗ d ↦{q} uj_units c s -∗ inner w None -∗
    uk_call api d (character_count s) (λ v, d ↦{q} uj_units c s ∗
      object_post inner owned (build model s w) v)%I.
  Proof.
    iIntros (Hfits Hd) "Hcode Hsvc Hchecks Hraw Hw".
    have Hvalid : uu_native (class_width c) s by split; [apply (uj_valid c)|apply uj_representable].
    iApply (wp_uu_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvalid Hd
      with "Hcode Hsvc [Hchecks] Hraw Hw").
    by iApply (us_measured _ _ _ _ _ Hvalid Hd with "Hchecks").
  Qed.
End Checked.
