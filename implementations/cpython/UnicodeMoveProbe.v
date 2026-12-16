From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveFields Payload
  SequenceCheck TruthDispatch Probe FieldValidity Increment CountWord GCHeader ObjectDropType
  UnicodeWriteChecks UnicodeModifiable UnicodeClass UnicodeMoveFields UnicodeMutable.
Require SnakeEyes.CPython.UnicodeWriteCode SnakeEyes.CPython.ContainerCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Probe.
  Context `{!refinedcG Σ}.

  (* Unlike a borrowed header, a block about to be reallocated
     needs to recover the complete cells from all three reads. *)
  Lemma read_um_integer api sl name p n :
    is_Some (index_of (sl_members sl) name) ->
    fntbl_entry api (payload_reader "op" sl name true) -∗
    reads_size (loc_in_bounds p (ly_size sl) ∗ integer_field (p at{sl}ₗ name) i64 n)
      (call_ptr api p) n.
  Proof.
    intros Hname. iIntros "#Hfn !>" (Φ) "[#Hb Hcell] Hnext".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. wp_bind.
    iApply ("Hlocal" with "Ha"). iIntros "Ha".
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    wp_bind. iApply (wp_get_member with "Hb"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_read_integer with "Hcell"). iIntros (v Hv) "Hcell".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("Hnext" with "[] [$Hb $Hcell]").
  Qed.

  Lemma um_hash_word api p n :
    fntbl_entry api UnicodeWriteCode.impl_PyUnicode_HASH -∗
    reads_size (loc_in_bounds p 40 ∗ integer_field (p +ₗ 24) i64 n) (call_ptr api p) n.
  Proof.
    iIntros "Hcode".
    iApply (read_um_integer _ UnicodeWriteCode.struct_write_ascii "hash" with "Hcode").
    by eexists.
  Qed.

  Lemma um_length_word api p n :
    fntbl_entry api ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    reads_size (loc_in_bounds p 40 ∗ integer_field (p +ₗ 16) i64 n) (call_ptr api p) n.
  Proof.
    iIntros "Hcode".
    iApply (read_um_integer _ ContainerCode.struct_ascii "length" with "Hcode").
    by eexists.
  Qed.

  Definition um_unique p t c :=
    (low_count p 1 ∗ upper_half p ∗ (loc_in_bounds p 40 ∗ integer_field (p +ₗ 24) i64 (-1)) ∗
      um_state p c ∗ type_word p t)%I.

  Lemma um_modify_word m api p c flags :
    modify_entries m api -∗
    reads_flag (um_unique p (mo_base m) c ∗ type_flags (mo_base m) flags)
      (call_ptr api p) true.
  Proof.
    iIntros "#Hcode".
    iPoseProof "Hcode" as "(_ & _ & _ & #Hhash & _ & #Htype & _)".
    iPoseProof (um_hash_word _ p (-1) with "Hhash") as "#Hhash_read".
    iPoseProof (um_state_access p c) as "#Hstate".
    iPoseProof (wp_Py_TYPE_word _ p (mo_base m) with "Htype") as "#Hget".
    iPoseProof (read_unicode_modifiable_from m api p (unhashed (mo_base m) c)
      _ _ _ (type_flags (mo_base m) flags) with
      "Hhash_read Hstate Hget Hcode [] []") as "#Hmodify";
      [iApply int_field_valid|iApply int_field_valid|].
    iEval (rewrite unhashed_modifiable) in "Hmodify". done.
  Qed.
End Probe.
