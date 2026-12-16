From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import UTF8ViewCode UnicodeDataCode UnicodeFlags UnicodeState.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Only compact ASCII objects use their actual data pointer for this view.
   A one-byte kind does not by itself say anything about the UTF-8 cache. *)
Definition utf8_inline n : bool := bool_decide (flag_bit n 6 = 1 ∧ flag_bit n 5 = 1).

Lemma utf8_inline_state n ascii compact :
  flag_bit n 6 = bool_to_Z ascii -> flag_bit n 5 = bool_to_Z compact ->
  utf8_inline n = andb ascii compact.
Proof. intros Ha Hc. rewrite /utf8_inline Ha Hc. by destruct ascii, compact. Qed.

Record view_flags := ViewFlags {
  view_ascii : loc;
  view_compact : loc;
  view_test : loc
}.

Section Test.
  Context `{!refinedcG Σ}.

  Definition view_flag_entries e :=
    (fntbl_entry (view_test e) (impl_PyUnicode_IS_COMPACT_ASCII (view_ascii e) (view_compact e)) ∗
     fntbl_entry (view_ascii e) impl_snakeeyes_unicode_ascii ∗
     fntbl_entry (view_compact e) impl_snakeeyes_unicode_compact)%I.

  Local Lemma wp_view_test cond yes no (Φ : val -> iProp Σ) :
    WP cond {{ v, WP IfE (IntOp u32) (Val v) yes no {{ Φ }} }} -∗
    WP IfE (IntOp u32) cond yes no {{ Φ }}.
  Proof. iIntros "H". wp_bind. done. Qed.

  Theorem wp_PyUnicode_IS_COMPACT_ASCII_from e p n (P : iProp Σ) :
    state_access p n P -∗
    view_flag_entries e -∗ P -∗
    WP call_ptr (view_test e) p {{ r,
      ⌜r = i2v (bool_to_Z (utf8_inline n)) i32⌝ ∗ P }}.
  Proof.
    iIntros "#Haccess (#Hfn & #Hascii & #Hcompact) Hstate".
    iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. rewrite /LogicalAnd. iApply wp_view_test.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_snakeeyes_unicode_ascii_from with "Haccess Hascii Hstate") as "Has".
    iApply (wp_wand with "Has"). iIntros (v) "[%Hv Hstate]".
    iApply (wp_if_int _ _ _ _ _ _ Hv).
    have Hb := flag_bit_range n 6.
    case_bool_decide as Ha'.
    - iApply wp_view_test. iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iPoseProof (wp_snakeeyes_unicode_compact_from with "Haccess Hcompact Hstate") as "Hc".
      iApply (wp_wand with "Hc"). iIntros (u) "[%Hu Hstate]".
      iApply (wp_if_int _ _ _ _ _ _ Hu).
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      have Hc := flag_bit_range n 5.
      case_bool_decide as Hc'.
      + have Heq : utf8_inline n = true by apply bool_decide_eq_true_2; lia.
        rewrite Heq. iApply @wp_value. iApply wps_return. by iFrame.
      + have Heq : utf8_inline n = false by apply bool_decide_eq_false_2; lia.
        rewrite Heq. iApply @wp_value. iApply wps_return. by iFrame.
    - have Heq : utf8_inline n = false by apply bool_decide_eq_false_2; lia.
      rewrite Heq. iApply @wp_value. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Theorem wp_PyUnicode_IS_COMPACT_ASCII e p n :
    view_flag_entries e -∗ state_byte p n -∗
    WP call_ptr (view_test e) p {{ r,
      ⌜r = i2v (bool_to_Z (utf8_inline n)) i32⌝ ∗ state_byte p n }}.
  Proof.
    iIntros "Hcode Hstate".
    iApply (wp_PyUnicode_IS_COMPACT_ASCII_from with "[] Hcode Hstate"). iApply state_access_byte.
  Qed.
End Test.
