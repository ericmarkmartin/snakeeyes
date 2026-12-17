From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell TruthOps UnicodeUnit
  UCS4Input UCS4Widen UnicodeMaximum FromWideClass UnicodeUnitPeak UnicodeUnitFrame
  UnicodeUnitEnd.

Local Open Scope Z_scope.

(* The local maximum has the same type as one input element. *)
Definition uu_checked width (store : bool) (x : expr) :=
  match width with
  | LongWidth => x
  | _ => if store then UnOp (CastOp (IntOp (unit_type width))) (IntOp u32) x
         else UnOp (CastOp (IntOp u32)) (IntOp (unit_type width)) x
  end.

Definition uu_measure e width f :=
  uu_checked width true (Call (Val (uu_max e))
    [(use{PtrOp} (Val (uf_units f)))%E; uu_end width f]).

Definition uu_limit width f :=
  uu_checked width false (use{IntOp (unit_type width)} (Val (uf_max f)))%E.

Section Measure.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (R : iProp Σ).

  Lemma wp_uu_checked width (store : bool) x n R Φ :
    n ∈ unit_type width ->
    WP x {{ v, ⌜val_to_Z v (if store then u32 else unit_type width) = Some n⌝ ∗ R }} -∗
    (∀ v, ⌜val_to_Z v (if store then unit_type width else u32) = Some n⌝ -∗ R -∗ Φ v) -∗
    WP uu_checked width store x {{ Φ }}.
  Proof.
    iIntros (Hfit) "Hread Hnext". have Hwide := unit_widens _ _ Hfit.
    destruct width, store.
    1-4: iApply wp_operand.
    all: iApply (wp_wand with "Hread"); iIntros (v) "[%Hv HR]".
    1-4: iApply (wp_integer_cast _ _ _ _ _ Hv); [done|iIntros (w Hw)].
    all: by iApply ("Hnext" with "[] HR").
  Qed.

  Lemma wp_uu_measure e width f d q s Φ :
    uu_native width s ->
    pointer_word (uf_units f) d -∗ integer_field (uf_count f) i64 (character_count s) -∗
    d ↦{q} native_units width s -∗
    (d ↦{q} native_units width s -∗ uu_scan (uu_max e) d q width s) -∗
    (∀ v, ⌜val_to_Z v (unit_type width) = Some (class_limit (fw_class s))⌝ -∗
      pointer_word (uf_units f) d -∗ integer_field (uf_count f) i64 (character_count s) -∗
      d ↦{q} native_units width s -∗ Φ v) -∗
    WP uu_measure e width f {{ Φ }}.
  Proof.
    iIntros (Hfit) "Hu Hn Hraw Hscan Hnext". rewrite /uu_measure.
    iDestruct (source_end_bounds with "Hraw") as "#Hend".
    iPoseProof (read_uu_end width f d (length s) with "Hend") as "#Hlimit".
    iApply (wp_uu_checked _ _ _ _ (pointer_word (uf_units f) d ∗
      integer_field (uf_count f) i64 (character_count s) ∗ d ↦{q} native_units width s)%I _
      (uu_limit_fits _ _ Hfit) with "[Hu Hn Hraw Hscan]").
    - iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (read_cursor with "Hu"). iIntros "Hu".
      iApply ("Hlimit" with "[$Hu $Hn]"). iIntros "[Hu Hn]".
      iApply (wp_wand with "(Hscan Hraw)"). iIntros (v) "[%Hv Hraw]". by iFrame.
    - iIntros (v Hv) "(Hu & Hn & Hraw)". by iApply ("Hnext" with "[] Hu Hn Hraw").
  Qed.

  Lemma wp_uu_limit width f n Φ :
    n ∈ unit_type width -> integer_field (uf_max f) (unit_type width) n -∗
    (∀ v, ⌜val_to_Z v u32 = Some n⌝ -∗ integer_field (uf_max f) (unit_type width) n -∗ Φ v) -∗
    WP uu_limit width f {{ Φ }}.
  Proof.
    iIntros (Hfit) "Hm Hnext". rewrite /uu_limit.
    iApply (wp_uu_checked width false _ n _ Φ Hfit with "[Hm] Hnext").
    iApply (wp_read_integer with "Hm"). iIntros (v Hv) "Hm". by iFrame.
  Qed.
End Measure.
