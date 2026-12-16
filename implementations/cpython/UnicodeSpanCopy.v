From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells Payload PayloadCall IntegerCell
  TruthOps UCS4Widen MemCopyModel UnicodeJoinProbe.

Local Open Scope Z_scope.

Definition uk_byte_count (b : loc) :=
  (UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val b)))%E.

Definition uk_copy_expr (api data h a : loc) (size : expr) :=
  Call (Val api) [UnOp (CastOp PtrOp) PtrOp (size_call_expr data h);
    (use{PtrOp} (Val a))%E; size].

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ) (bytes : val).

  Lemma read_uk_byte_count b n :
    0 ≤ n -> ⊢ uj_value (integer_field b i64 n) (uk_byte_count b) u64 n.
  Proof.
    intros Hn. iIntros "!>" (Φ) "Hb Hnext".
    rewrite /uk_byte_count. iApply wp_operand.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    have Hsigned := val_to_Z_in_range _ _ _ Hv.
    have Hu : n ∈ u64.
    { change (-2^63 ≤ n ≤ 2^63 - 1) in Hsigned. change (0 ≤ n ≤ 2^64 - 1). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hv Hu). iIntros (r Hr).
    by iApply ("Hnext" with "[] Hb").
  Qed.

  (* The allocation supplies a disjoint destination, including the
     empty singleton where the writable extent is exactly zero. *)
  Definition uk_copy api data p bytes R :=
    (∃ T dst (old : val), ⌜length old = length bytes⌝ ∗
      reads_ptr T (call_ptr data p) dst ∗ fntbl_entry api memcpy_body ∗
      T ∗ dst ↦ old ∗ (T -∗ dst ↦ bytes -∗ R))%I.

  Lemma wp_uk_copy api data h a b size p d q n bytes R Φ :
    uj_value (integer_field b i64 n) size u64 (Z.of_nat (length bytes)) -∗
    pointer_word h p -∗ pointer_word a d -∗ integer_field b i64 n -∗ d ↦{q} bytes -∗
    uk_copy api data p bytes R -∗
    (∀ v, pointer_word h p -∗ pointer_word a d -∗ integer_field b i64 n -∗
      d ↦{q} bytes -∗ R -∗ Φ v) -∗
    WP uk_copy_expr api data h a size {{ Φ }}.
  Proof.
    iIntros "#Hsize Hh Ha Hb Hbytes (%T & %dst & %old & %Hlen & Hread & Hcopy & HT & Hold & Hdone) Hnext".
    iPoseProof (read_payload_word h with "Hread") as "#Hto".
    iPoseProof (read_cast with "Hto") as "#Hdst".
    rewrite /uk_copy_expr. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hdst" with "[$Hh $HT]"). iIntros "[Hh HT]".
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply ("Hsize" with "Hb"). iIntros (v Hv) "Hb".
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hlen Hv with "Hcopy Hold Hbytes") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "(_ & Hresult & Hbytes)".
    by iApply ("Hnext" with "Hh Ha Hb Hbytes (Hdone HT Hresult)").
  Qed.
End Copy.
