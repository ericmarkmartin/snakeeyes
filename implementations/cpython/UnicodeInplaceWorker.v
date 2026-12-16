From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell Increment CountWord FieldValidity
  SizeDispatch TypeChecks SequenceCheck UnicodeState UnicodeFlags UnicodeModifiable UnicodeWriteChecks
  UnicodeJoinFrame UnicodeResizeGuard UnicodeResizeMove UnicodeResizeWorker UnicodeMoveFrame
  UnicodeMoveProbe UnicodeInplaceFrame UnicodeInplace.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope Z_scope.

Lemma uin_modifiable m bits :
  interned_bits bits = 0 -> modifiable m (WriteInfo (mo_base m) 1 (-1) bits) = true.
Proof.
  intros Hbits. rewrite /modifiable /= Hbits. by rewrite /same_type bool_decide_eq_true.
Qed.

Section Worker.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uin_worker e m :=
    (fntbl_entry (ur_worker (um_resize e)) (ur_worker_body (um_resize e)) ∗
     fntbl_entry (uj_length (ur_common (um_resize e))) ContainerCode.impl_PyUnicode_GET_LENGTH ∗
     modify_entries m (ur_modifiable (um_resize e)) ∗
     fntbl_entry (ur_inplace (um_resize e)) (uin_body e))%I.

  Definition uin_owner p m flags :=
    (low_count p 1 ∗ upper_half p ∗ unicode_hash p (-1) ∗
     object_type p (mo_base m) ∗ type_flags (mo_base m) flags)%I.

  (* Neither branch of resize_inplace changes the outer object
     slot. The modifiability check still reads the exact type. *)
  Theorem wp_unicode_resize_indirect e m pv p v old n bits flags Φ :
    val_to_Z v i64 = Some n -> 0 < n -> old ≠ n ->
    interned_bits bits = 0 -> flag_bit bits 5 = 0 ->
    uin_worker e m -∗
    fntbl_entry (ur_is_compact (um_resize e)) UnicodeDataCode.impl_snakeeyes_unicode_compact -∗
    pointer_word pv p -∗ loc_in_bounds p 40 -∗ integer_field (p +ₗ 16) i64 old -∗
    state_byte p bits -∗ uin_owner p m flags -∗
    (pointer_word pv p -∗ integer_field (p +ₗ 16) i64 old -∗ state_byte p bits -∗
      uin_owner p m flags -∗ uin_resize e p n Φ) -∗
    WP call_index (ur_worker (um_resize e)) pv v {{ Φ }}.
  Proof.
    iIntros (Hv Hn Hdiff Hi Hc) "(Hworker & Hlength & Hmodify & Hresize) #Hcompact
      Hslot #Hb Hlen Hstate (Hlo & Hhi & Hhash & Htype & Hflags) Hnext".
    iApply (wp_unicode_resize _ _ _ _ _ _ Hv with "Hworker").
    iExists p, old, (loc_in_bounds p 40 ∗ integer_field (p +ₗ 16) i64 old)%I.
    iFrame "Hslot Hb Hlen". iSplitL "Hlength"; first by iApply um_length_word.
    iIntros "Hslot [_ Hlen]". rewrite bool_decide_eq_false_2; last done.
    rewrite /ur_changed bool_decide_eq_false_2; last lia.
    set info := WriteInfo (mo_base m) 1 (-1) bits.
    iExists (modify_fields p info ∗ type_flags (mo_base m) flags)%I, true.
    iSplitL "Hmodify".
    { iPoseProof (read_unicode_modifiable m _ p info (type_flags (mo_base m) flags)
        with "Hmodify [] []") as "Hread"; [iApply int_field_valid|iApply int_field_valid|].
      iEval (rewrite /info (uin_modifiable m bits Hi)) in "Hread". done. }
    iSplitL "Hlo Hhi Hhash Hstate Htype Hflags"; first by iFrame.
    iIntros "[(Hlo & Hhi & Hhash & Hstate & Htype) Hflags]".
    iExists (state_byte p bits), false. iFrame "Hstate".
    iSplitR.
    { iIntros "!>" (Ψ) "Hbyte Hk".
      iPoseProof (wp_snakeeyes_unicode_compact with "Hcompact Hbyte") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hbyte]".
      iApply ("Hk" with "[] Hbyte"). by rewrite Hr Hc. }
    iIntros "Hstate". iApply (uin_call _ _ _ _ Hn with "Hresize").
    by iApply ("Hnext" with "Hslot Hlen Hstate [$Hlo $Hhi $Hhash $Htype $Hflags]").
  Qed.
End Worker.
