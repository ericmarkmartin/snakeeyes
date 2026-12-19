From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import MemCompare UnicodeUnit UCS4Input UnicodeComparePlan
  UnicodeCompareFrame UnicodeCompareSwitch UnicodeCompareInit UnicodeCompareInline UnicodeCompareTie
  UnicodeCompareWords UnicodeCompareLibrary.

Definition uo_x arm :=
  match arm with UOBytes => ByteWidth | UOWide => LongWidth | UOLoop k => uo_left k end.
Definition uo_y arm :=
  match arm with UOBytes => ByteWidth | UOWide => LongWidth | UOLoop k => uo_right k end.

Lemma uo_selection x y : uo_x (uo_select x y) = x ∧ uo_y (uo_select x y) = y.
Proof. by destruct x, y. Qed.

Section Case.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  (* Use exactly the relevant library contract. No library proof
     appears in any of the seven inline-loop cases. *)
  Definition uo_support e arm :=
    match arm with
    | UOBytes => mem_compare (uo_bytes e)
    | UOWide => wide_compare (uo_wide e)
    | UOLoop _ => True%I
    end.

  Definition uo_live arm d P : Prop :=
    match arm with UOLoop _ => P ⊢ alloc_alive_loc d | _ => True end.

  Lemma wps_uo_case e a b f arm d r α β s t P Φ :
    length s = length t ->
    uo_native d (uo_x arm) s -> uo_native r (uo_y arm) t -> uo_live arm d P ->
    uo_support e arm -∗ uo_spans f d r (character_count s) -∗ uo_free f arm -∗
    d ↦{α} native_units (uo_x arm) s -∗ r ↦{β} native_units (uo_y arm) t -∗ P -∗
    (uo_spans f d r (character_count s) -∗ uo_free f arm -∗
      d ↦{α} native_units (uo_x arm) s -∗ r ↦{β} native_units (uo_y arm) t -∗ P -∗
      uo_tail (uo_blocks e a b f) Φ (compare_text s t)) -∗
    WPs Goto (uo_entry arm) {{ uo_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hlen Hs Ht Hlive) "Hlib Hspan Hfree Hs Ht HP Hnext".
    destruct arm as [| |k].
    - iApply (wps_uo_library e a b f false _ _ _ _ _ _ _ Hlen Hs Ht with "Hlib Hspan Hfree Hs Ht").
      iIntros "Hspan Hfree Hs Ht". by iApply ("Hnext" with "Hspan Hfree Hs Ht HP").
    - iApply (wps_uo_library e a b f true _ _ _ _ _ _ _ Hlen Hs Ht with "Hlib Hspan Hfree Hs Ht").
      iIntros "Hspan Hfree Hs Ht". by iApply ("Hnext" with "Hspan Hfree Hs Ht HP").
    - have Hend : P ⊢ alloc_alive_loc (source_at d (uo_left k) (length s)).
      { iIntros "HP". iApply (alloc_alive_loc_mono d); first done. by iApply Hlive. }
      by iApply (wps_uo_inline _ _ _ _ _ _ _ _ _ _ _ _ _ Hlen Hs Ht Hend
        with "Hspan Hfree Hs Ht HP Hnext").
  Qed.
End Case.
