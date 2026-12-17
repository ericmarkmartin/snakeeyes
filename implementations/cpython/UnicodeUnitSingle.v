From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell TruthOps UnicodeUnit
  UCS4Input UCS4Widen UnicodeFirstUnit UnicodeUnitFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uu_one width :=
  match width with ByteWidth => "#6" | ShortWidth => "#18" | LongWidth => "#29" end.
Definition uu_arg width :=
  match width with ByteWidth => u8 | _ => u32 end.

Definition uu_first width f :=
  let x := uk_first (uf_units f) width in
  match width with ShortWidth => UnOp (CastOp (IntOp u32)) (IntOp u16) x | _ => x end.

Lemma uu_first_lookup e width f :
  uu_blocks e width f !! uu_one width =
    Some (Return (Call (Val (uu_single e)) [uu_first width f])).
Proof. by destruct width. Qed.

Section Single.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_uu_first width f d q c Φ :
    has_layout_loc d (it_layout (unit_type width)) -> c ∈ unit_type width ->
    pointer_word (uf_units f) d -∗ d ↦{q} native_units width [c] -∗
    (∀ v, ⌜val_to_Z v (uu_arg width) = Some c⌝ -∗
      pointer_word (uf_units f) d -∗ d ↦{q} native_units width [c] -∗ Φ v) -∗
    WP uu_first width f {{ Φ }}.
  Proof.
    iIntros (Hd Hc) "Hu Hraw Hnext".
    have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ Hc).
    destruct width.
    - iApply (wp_uk_first _ _ _ _ _ _ Hd Hc with "Hu Hraw").
      iIntros "Hu Hraw". by iApply ("Hnext" with "[] Hu Hraw").
    - iApply wp_operand. iApply (wp_uk_first _ _ _ _ _ _ Hd Hc with "Hu Hraw").
      iIntros "Hu Hraw".
      iApply (wp_integer_cast _ _ _ _ _ Hv (unit_widens _ _ Hc)). iIntros (v Hw).
      by iApply ("Hnext" with "[] Hu Hraw").
    - iApply (wp_uk_first _ _ _ _ _ _ Hd Hc with "Hu Hraw").
      iIntros "Hu Hraw". by iApply ("Hnext" with "[] Hu Hraw").
  Qed.

  Definition uu_character e width c Φ :=
    (∀ v, ⌜val_to_Z v (uu_arg width) = Some c⌝ -∗ WP Call (Val (uu_single e)) [Val v] {{ Φ }})%I.

  Lemma wps_uu_one e width f d q c Φ :
    has_layout_loc d (it_layout (unit_type width)) -> c ∈ unit_type width ->
    pointer_word (uf_units f) d -∗ integer_field (uf_count f) i64 1 -∗
    uu_free width f -∗ d ↦{q} native_units width [c] -∗ uu_character e width c Φ -∗
    WPs Goto (uu_one width) {{ uu_blocks e width f,
      uu_post width f (λ r, d ↦{q} native_units width [c] ∗ Φ r)%I }}.
  Proof.
    iIntros (Hd Hc) "Hu Hn Hfree Hraw Hcall".
    iApply (wps_goto _ _ _ _ (uu_first_lookup e width f)). iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_uu_first width f _ _ _ _ Hd Hc with "Hu Hraw"). iIntros (v Hv) "Hu Hraw".
    iSpecialize ("Hcall" $! v with "[]"); first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hout".
    iDestruct (forget_word with "Hu") as "Hu". iDestruct (forget_integer with "Hn") as "Hn".
    iApply wps_return. rewrite /uu_post. by iFrame.
  Qed.
End Single.
