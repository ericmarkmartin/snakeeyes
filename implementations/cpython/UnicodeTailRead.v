From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells IntegerCell TruthOps UCS4Widen
  UnicodeClass UnicodeUnit UnicodeFetch UnicodeJoinProbe UnicodeJoinSource UnicodeTailFrame UnicodeTailLoad.

Local Open Scope Z_scope.

Definition ut_read_at e (k d : loc) index :=
  Call (Val (ut_read e)) [UnOp (CastOp (IntOp i32)) (IntOp i32) (use{IntOp i32} (Val k))%E;
    UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val d))%E; index].

Definition ut_at (a : loc) := (use{IntOp i64} (Val a))%E.
Definition ut_add f k := ((ut_at (ut_pos f)) +{IntOp i64, IntOp i64} (ut_at k))%E.
Definition ut_zero := UnOp (CastOp (IntOp i64)) (IntOp i32) (Val (i2v 0 i32)).

Section Read.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ) (s : text).

  Definition ut_readable e p x s P :=
    (□ ∀ kv iv i a, ⌜val_to_Z kv i32 = Some (class_kind (ui_class x))⌝ -∗
      ⌜val_to_Z iv i64 = Some i⌝ -∗ ⌜0 ≤ i⌝ -∗ ⌜s !! Z.to_nat i = Some a⌝ -∗
      uj_value P (unicode_fetch (ut_read e) kv (ui_payload p x) iv) u32 a)%I.

  (* The same source resource is returned before evaluating another
     PyUnicode_READ. The operands can refer to the same storage. *)
  Lemma ut_fetch e k d p x s P R index i a :
    0 ≤ i -> s !! Z.to_nat i = Some a ->
    ut_readable e p x s P -∗ reads_size R index i -∗
    uj_value (ut_side k d p x ∗ P ∗ R) (ut_read_at e k d index) u32 a.
  Proof.
    iIntros (Hi Hlookup). iIntros "#Hread #Hindex !>" (Φ) "([Hk Hd] & HP & HR) Hnext".
    rewrite /ut_read_at. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_read_integer with "Hk"). iIntros (kv Hkv) "Hk".
    iApply (wp_integer_cast _ _ _ _ _ Hkv); first exact (val_to_Z_in_range _ _ _ Hkv).
    iIntros (v Hv). iApply (read_cast with "[] Hd"); first iApply read_cursor.
    iIntros "Hd". iApply ("Hindex" with "HR"). iIntros (iv Hiv) "HR".
    iApply ("Hread" $! v iv i a with "[] [] [] [] HP"); try done.
    iIntros (r Hr) "HP". by iApply ("Hnext" with "[] [$Hk $Hd $HP $HR]").
  Qed.

  Definition ut_address f k off i :=
    (integer_field (ut_pos f) i64 off ∗ integer_field k i64 i)%I.

  Lemma ut_first_address f k off i :
    ⊢ reads_size (ut_address f k off i) (ut_at (ut_pos f)) (off + 0).
  Proof.
    rewrite Z.add_0_r. iIntros "!>" (Φ) "[Ho Hi] Hnext".
    iApply (wp_read_integer with "Ho"). iIntros (v Hv) "Ho". by iApply ("Hnext" with "[] [$Ho $Hi]").
  Qed.

  Lemma ut_first_index R : ⊢ reads_size R ut_zero 0.
  Proof.
    iIntros "!>" (Φ) "HR Hnext". rewrite /ut_zero.
    iApply (wp_integer_cast _ _ 0); [done|done|]. iIntros (v Hv). by iApply ("Hnext" with "[] HR").
  Qed.

  Lemma ut_index_value f k off i :
    ⊢ reads_size (ut_address f k off i) (ut_at k) i.
  Proof.
    iIntros "!>" (Φ) "[Ho Hi] Hnext".
    iApply (wp_read_integer with "Hi"). iIntros (v Hv) "Hi". by iApply ("Hnext" with "[] [$Ho $Hi]").
  Qed.

  Lemma ut_index_address f k off i :
    (off+i) ∈ i64 -> ⊢ reads_size (ut_address f k off i) (ut_add f k) (off+i).
  Proof.
    iIntros (Hfit). iIntros "!>" (Φ) "[Ho Hi] Hnext". rewrite /ut_add.
    iApply wp_left_operand. iApply (wp_read_integer with "Ho"). iIntros (v Hv) "Ho".
    iApply wp_right_operand. iApply (wp_read_integer with "Hi"). iIntros (w Hw) "Hi".
    iApply (wp_int_arithop _ _ _ _ off i (off+i)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] [$Ho $Hi]"). by rewrite (val_to_of_Z _ _ _ _ Hr).
  Qed.
End Read.
