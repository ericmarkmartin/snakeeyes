From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells IntegerCell TruthOps UCS4Widen
  UnicodeClass UnicodeUnit UnicodeFetch UnicodeJoinProbe UnicodeJoinSource UnicodeRegisters.

Local Open Scope Z_scope.

Definition unicode_local_at e (k d : loc) index :=
  Call (Val e) [UnOp (CastOp (IntOp i32)) (IntOp i32) (use{IntOp i32} (Val k))%E;
    UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val d))%E; index].

Section Read.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ) (s : text).

  Definition unicode_indexed e p x s P :=
    (□ ∀ kv iv i a, ⌜val_to_Z kv i32 = Some (class_kind (ui_class x))⌝ -∗
      ⌜val_to_Z iv i64 = Some i⌝ -∗ ⌜0 ≤ i⌝ -∗ ⌜s !! Z.to_nat i = Some a⌝ -∗
      uj_value P (unicode_fetch e kv (ui_payload p x) iv) u32 a)%I.

  (* The same source resource is returned before evaluating another
     PyUnicode_READ. The operands can refer to the same storage. *)
  Lemma unicode_fetch_local e k d p x s P R index i a :
    0 ≤ i -> s !! Z.to_nat i = Some a ->
    unicode_indexed e p x s P -∗ reads_size R index i -∗
    uj_value (unicode_registers_at k d (class_kind (ui_class x)) (ui_payload p x) ∗ P ∗ R)
      (unicode_local_at e k d index) u32 a.
  Proof.
    iIntros (Hi Hlookup). iIntros "#Hread #Hindex !>" (Φ) "([Hk Hd] & HP & HR) Hnext".
    rewrite /unicode_local_at. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_read_integer with "Hk"). iIntros (kv Hkv) "Hk".
    iApply (wp_integer_cast _ _ _ _ _ Hkv); first exact (val_to_Z_in_range _ _ _ Hkv).
    iIntros (v Hv). iApply (read_cast with "[] Hd"); first iApply read_cursor.
    iIntros "Hd". iApply ("Hindex" with "HR"). iIntros (iv Hiv) "HR".
    iApply ("Hread" $! v iv i a with "[] [] [] [] HP"); try done.
    iIntros (r Hr) "HP". by iApply ("Hnext" with "[] [$Hk $Hd $HP $HR]").
  Qed.

End Read.
