From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ReserveCells TruthOps UnicodeUnit UCS4Input
  UCS4Widen UnicodeJoinProbe UnicodeScanClass UnicodeScanWindow.

Local Open Scope Z_scope.

Definition us_load a width i := (use{IntOp (unit_type width)} (ucs_at a width i))%E.

(* Unsigned 16-bit operands promote to int before the bitwise OR.
   A 32-bit operand is already unsigned int, requiring no cast. *)
Definition us_promoted w := match w with Scan16 => i32 | Scan32 => u32 end.
Definition us_cast w from to (x : expr) :=
  match w with Scan16 => UnOp (CastOp (IntOp to)) (IntOp from) x | Scan32 => x end.

Lemma us_promote_ok w n :
  n ∈ unit_type (us_width w) -> n ∈ us_promoted w.
Proof.
  destruct w; last done.
  change (0 ≤ n ≤ 65535 -> -2^31 ≤ n ≤ 2^31-1). lia.
Qed.

Section Read.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Lemma us_window_index d width s i x R :
    s !! i = Some x -> us_window d width s R -∗
    us_window (source_at d width i) width [x] R.
  Proof.
    intros Hx. iIntros "#Hview".
    have Hlen : length (take i s) = i by rewrite length_take Nat.min_l; [done|apply lookup_lt_Some in Hx; lia].
    iPoseProof (us_suffix d width (take i s) (x :: drop (S i) s) R with "[]") as "#Hrest".
    { by rewrite (take_drop_middle s i x Hx). }
    iEval (rewrite Hlen) in "Hrest". by iApply (us_prefix _ _ [x] (drop (S i) s) with "Hrest").
  Qed.

  Lemma read_us_load a d width i x s R :
    Z.of_nat i ∈ i32 -> s !! i = Some x ->
    has_layout_loc d (it_layout (unit_type width)) -> x ∈ unit_type width ->
    us_window d width s R -∗
    uj_value (pointer_word a d ∗ R) (us_load a width i) (unit_type width) x.
  Proof.
    iIntros (Hi Hx Hd Hfit) "#Hwindow". iIntros "!>" (Φ) "[Ha HR] Hnext".
    iPoseProof (us_window_index _ _ _ _ _ _ Hx with "Hwindow") as "#Hone".
    iDestruct ("Hone" with "HR") as (q P _) "(Hraw & HP & Hclose)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hraw") as "#Hb".
    rewrite /us_load. wp_bind. iApply (read_ucs_at _ _ _ _ Hi with "Hb Ha"). iIntros "Ha".
    have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ Hfit).
    iEval (rewrite /native_units /= app_nil_r) in "Hraw".
    iApply (wp_deref with "Hraw"); [by right|apply val_to_of_loc|by apply source_at_alignment|exact (i2v_length _ _)|].
    iNext. iIntros (st) "Hraw". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("Hnext" with "[] [$Ha Hraw HP Hclose]"); first done.
    iApply ("Hclose" with "[Hraw] HP"). by rewrite /native_units /= app_nil_r.
  Qed.

  Lemma read_us_cast w from to x n R :
    (w = Scan32 -> from = to) -> n ∈ to ->
    uj_value R x from n -∗ uj_value R (us_cast w from to x) to n.
  Proof.
    intros Heq Hn. destruct w.
    - iIntros "#Hread !>" (Φ) "HR Hnext". iApply wp_operand.
      iApply ("Hread" with "HR"). iIntros (u Hu) "HR".
      iApply (wp_integer_cast _ _ _ _ _ Hu Hn). iIntros (v Hv).
      by iApply ("Hnext" with "[] HR").
    - rewrite (Heq eq_refl). by iIntros "$".
  Qed.
End Read.
