From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck Payload Increment CountWord
  TupleNewCode TupleUnique UnicodeWriteCode UnicodeState TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition interned_bits n := Z.land (n ≫ 0) 3.

Lemma interned_bits_range n : 0 ≤ interned_bits n < 4.
Proof.
  rewrite /interned_bits. change 3 with (Z.ones 2).
  rewrite Z.land_ones; last done. by apply Z.mod_pos_bound.
Qed.

Section Checks.
  Context `{!refinedcG Σ}.

  Lemma wp_snakeeyes_unicode_interned_from api p n (P : iProp Σ) :
    state_access p n P -∗
    fntbl_entry api impl_snakeeyes_unicode_interned -∗ P -∗
    WP call_ptr api p {{ r, ⌜val_to_Z r u32 = Some (interned_bits n)⌝ ∗ P }}.
  Proof.
    iIntros "#Haccess Hfn Hstate". iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
    iApply (wp_state_bits_from _ _ _ 0 3 _ _ Ha with "Haccess Ha Hstate"); [lia|done|done|].
    iIntros (v Hv) "Ha Hstate". iApply (wp_integer_cast _ _ _ _ _ Hv).
    { change (0 ≤ interned_bits n ≤ 4294967295). have := interned_bits_range n. lia. }
    iIntros (r Hr). iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iFrame.
  Qed.

  Lemma wp_snakeeyes_unicode_interned api p n :
    fntbl_entry api impl_snakeeyes_unicode_interned -∗ state_byte p n -∗
    WP call_ptr api p {{ r, ⌜val_to_Z r u32 = Some (interned_bits n)⌝ ∗ state_byte p n }}.
  Proof.
    iIntros "Hfn Hstate".
    iApply (wp_snakeeyes_unicode_interned_from with "[] Hfn Hstate"). iApply state_access_byte.
  Qed.

  Definition unicode_hash p h := int_field p struct_write_ascii "hash" i64 h.

  Lemma read_PyUnicode_HASH api p h :
    fntbl_entry api impl_PyUnicode_HASH -∗
    reads_size (unicode_hash p h) (call_ptr api p) h.
  Proof.
    iIntros "Hfn".
    by iApply (read_payload_field api "op" struct_write_ascii "hash" true with "Hfn"); first eexists.
  Qed.

  Lemma read_unique_reference api count p refs :
    fntbl_entry api (impl__PyObject_IsUniquelyReferenced count) -∗
    fntbl_entry count impl_Py_REFCNT -∗
    reads_flag (low_count p refs ∗ upper_half p) (call_ptr api p) (bool_decide (refs = 1)).
  Proof.
    iIntros "#Hfn #Hcount !>" (Φ) "[Hlo Hhi] Hnext".
    iApply (wp_unary _ _ "ob" with "Hfn"). iIntros (a Q Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (read_Py_REFCNT _ p refs with "Hcount") as "#Hread".
    iApply ("Hread" with "[$Hlo $Hhi]"). iIntros (v Hv) "[Hlo Hhi]".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ refs 1); [done|done|]. iNext. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iApply ("Hnext" with "[] [$Hlo $Hhi]"). by rewrite i2v_bool_Some.
  Qed.
End Checks.
