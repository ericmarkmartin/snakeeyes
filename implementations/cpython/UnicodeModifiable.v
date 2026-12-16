From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch Binary.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks
  SequenceCheck Payload FeatureSizes Increment CountWord TupleNewCode UnicodeWriteCode
  UnicodeState UnicodeWriteChecks UnicodeFetch.
Require SnakeEyes.CPython.ProtocolCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record modify_env := ModifyEnv {
  mo_base : loc; mo_hash : loc; mo_exact : loc; mo_unique : loc;
  mo_interned : loc; mo_count : loc; mo_type : loc
}.

Definition modify_body e :=
  impl_unicode_modifiable (mo_base e) (mo_hash e) (mo_exact e) (mo_unique e) (mo_interned e).

Record write_info := WriteInfo {
  wi_type : loc; wi_count : Z; wi_hash : Z; wi_byte : Z
}.

Definition modifiable e s :=
  if bool_decide (wi_count s = 1) then
    if bool_decide (wi_hash s ≠ -1) then false
    else if bool_decide (interned_bits (wi_byte s) ≠ 0) then false
    else same_type (wi_type s) (mo_base e)
  else false.

Section Modify.
  Context `{!refinedcG Σ}.

  Definition modify_entries e api :=
    (fntbl_entry api (modify_body e) ∗
      fntbl_entry (mo_unique e) (impl__PyObject_IsUniquelyReferenced (mo_count e)) ∗
      fntbl_entry (mo_count e) impl_Py_REFCNT ∗
      fntbl_entry (mo_hash e) impl_PyUnicode_HASH ∗
      fntbl_entry (mo_interned e) impl_snakeeyes_unicode_interned ∗
      fntbl_entry (mo_type e) ProtocolCode.impl_Py_TYPE ∗
      fntbl_entry (mo_exact e) (ProtocolCode.impl_Py_IS_TYPE (mo_type e)))%I.

  Definition modify_fields p s :=
    (low_count p (wi_count s) ∗ upper_half p ∗ unicode_hash p (wi_hash s) ∗
      state_byte p (wi_byte s) ∗ object_type p (wi_type s))%I.

  Definition unique_entries e api :=
    (fntbl_entry api (modify_body e) ∗
      fntbl_entry (mo_unique e) (impl__PyObject_IsUniquelyReferenced (mo_count e)) ∗
      fntbl_entry (mo_count e) impl_Py_REFCNT)%I.

  Lemma wp_modify_unique e api p n (Φ : val -> iProp Σ) :
    unique_entries e api -∗ low_count p n -∗ upper_half p -∗
    ((⌜bool_decide (n = 1) = false⌝ -∗ low_count p n -∗ upper_half p -∗ Φ (i2v 0 i32)) ∧
      (⌜bool_decide (n = 1) = true⌝ -∗ ∀ a, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗
        low_count p n -∗ upper_half p -∗
        WPs Goto "#1" {{ pointer_blocks (modify_body e) "unicode" a, λ v, a ↦|void*| ∗ Φ v }})) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "(#Hfn & #Hunique & #Hcount) Hlo Hhi Hnext".
    iApply (wp_pointer_blocks "unicode" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". read_jump. wps_bind. iApply wp_right_operand.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (read_unique_reference _ _ p n with "Hunique Hcount") as "#Hread".
    iApply ("Hread" with "[$Hlo $Hhi]"). iIntros (v Hv) "[Hlo Hhi]".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z (bool_decide (n = 1))));
      [done|done|]. iNext.
    destruct (bool_decide (n = 1)) eqn:Hone; last first.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. read_jump. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer _ _ Ha with "Ha").
      iDestruct "Hnext" as "[Hno _]". by iApply ("Hno" with "[] Hlo Hhi").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. read_jump.
      iDestruct "Hnext" as "[_ Hyes]". by iApply ("Hyes" with "[] [] Ha Hlo Hhi").
  Qed.

  (* For shared objects the first guard decides the result. The proof
     needs no hash, state or type field and no code for later checks. *)
  Lemma read_unicode_shared e api p n :
    n ≠ 1 -> unique_entries e api -∗
    reads_flag (low_count p n ∗ upper_half p) (call_ptr api p) false.
  Proof.
    iIntros (Hshared) "#Hcode !>". iIntros (Φ) "[Hlo Hhi] Hnext".
    iApply (wp_modify_unique with "Hcode Hlo Hhi"). iSplit.
    - iIntros "_ Hlo Hhi". by iApply ("Hnext" with "[] [$Hlo $Hhi]").
    - iIntros "%Hone". rewrite bool_decide_false in Hone; done.
  Qed.

  Local Ltac modify_return Ha :=
    read_jump; iApply wps_return;
    iSplitL "Ha"; [by iApply (forget_pointer _ _ Ha with "Ha")|];
    iApply ("Hnext" with "[] [$Hlo $Hhi $Hhash $Hstate $Htype $HR]"); done.

  (* Each check short-circuits. In particular a private, uninterned
     record with a cached hash is already disqualified, and the exact
     type test is the last operation. *)
  Theorem read_unicode_modifiable_from e api p s (H S T R : iProp Σ) :
    reads_size H (call_ptr (mo_hash e) p) (wi_hash s) -∗
    state_access p (wi_byte s) S -∗ reads_ptr T (call_ptr (mo_type e) p) (wi_type s) -∗
    modify_entries e api -∗ valid_pointer R (wi_type s) -∗ valid_pointer R (mo_base e) -∗
    reads_flag ((low_count p (wi_count s) ∗ upper_half p ∗ H ∗ S ∗ T) ∗ R) (call_ptr api p) (modifiable e s).
  Proof.
    iIntros "#Hhash_read #Hstate_access #Htype_read (#Hfn & #Hunique & #Hcount & _ & #Hintern & _ & #Hexact)
      #Ht #Hbase !>" (Φ) "((Hlo & Hhi & Hhash & Hstate & Htype) & HR) Hnext".
    iApply (wp_modify_unique e with "[$Hfn $Hunique $Hcount] Hlo Hhi"). iSplit.
    { iIntros "%Hone Hlo Hhi". rewrite /modifiable Hone.
      by iApply ("Hnext" with "[] [$Hlo $Hhi $Hhash $Hstate $Htype $HR]"). }
    iIntros (Hone a Ha) "Ha Hlo Hhi". rewrite /modifiable Hone. read_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply ("Hhash_read" with "Hhash"). iIntros (h Hh) "Hhash".
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]. iNext.
    iApply (wp_int_ne _ _ _ (wi_hash s) (-1)); [done|done|]. iNext.
    destruct (bool_decide (wi_hash s ≠ -1)).
    { iApply (wps_if _ _ _ _ _ _ _ 1); first done. modify_return Ha. }
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. read_jump. read_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (wp_snakeeyes_unicode_interned_from with "Hstate_access Hintern Hstate") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[%Hr Hstate]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hr).
    destruct (bool_decide (interned_bits (wi_byte s) ≠ 0)); first by modify_return Ha.
    read_jump. read_jump. wps_bind. iApply wp_right_operand. rewrite /AddrOf.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext. iApply @wp_value.
    iPoseProof (read_Py_IS_TYPE_from _ _ p with "Ht Hbase Htype_read Hexact") as "#Hexact_read".
    iApply ("Hexact_read" with "[$Htype $HR]"). iIntros (x Hx) "[Htype HR]".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z (same_type (wi_type s) (mo_base e))));
      [done|done|]. iNext.
    destruct (same_type (wi_type s) (mo_base e)).
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. read_jump. modify_return Ha.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. modify_return Ha.
  Qed.

  Theorem read_unicode_modifiable e api p s R :
    modify_entries e api -∗ valid_pointer R (wi_type s) -∗ valid_pointer R (mo_base e) -∗
    reads_flag (modify_fields p s ∗ R) (call_ptr api p) (modifiable e s).
  Proof.
    iIntros "#Hcode Ht Hbase".
    iPoseProof "Hcode" as "(_ & _ & _ & #Hhash & _ & #Htype & _)".
    iApply (read_unicode_modifiable_from _ _ _ _ (unicode_hash p (wi_hash s))
      (state_byte p (wi_byte s)) (object_type p (wi_type s)) R with "[] [] [] Hcode Ht Hbase").
    - by iApply read_PyUnicode_HASH.
    - iApply state_access_byte.
    - by iApply wp_Py_TYPE.
  Qed.
End Modify.
