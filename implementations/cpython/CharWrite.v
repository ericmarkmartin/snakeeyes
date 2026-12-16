From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import UnicodeCharCode CharFrame CharKind CharData TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record character_env := CharacterEnv {
  ch_data : loc; ch_new : loc; ch_cached : loc; ch_kind : loc
}.

Definition character_body e :=
  impl_unicode_char (ch_data e) (ch_new e) (ch_cached e) (ch_kind e).
Definition character_blocks e := local_blocks (character_body e) "ch" "unicode".

Section Write.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_character_result e a m v u Φ :
    has_layout_loc m void* ->
    a ↦ v -∗ m ↦ val_of_loc u -∗ Φ (val_of_loc u) -∗
    WPs Goto "#3" {{ character_blocks e a m, scalar_local_post a m v Φ }}.
  Proof.
    iIntros (Hm) "Ha Hm Hresult". char_jump.
    by iApply (wps_return_local_pointer with "Ha Hm Hresult").
  Qed.

  (* A BMP code point fits in u16, including an isolated surrogate.
     Larger code points use the full original Py_UCS4 value. *)
  Lemma wps_character_write e a m v n u Φ :
    has_layout_loc a (it_layout u32) -> has_layout_loc m void* ->
    val_to_Z v u32 = Some n ->
    a ↦ v -∗ m ↦ val_of_loc u -∗
    fntbl_entry (ch_kind e) impl_snakeeyes_unicode_kind -∗
    character_space (ch_data e) u n (Φ (val_of_loc u)) -∗
    WPs Goto "#2" {{ character_blocks e a m, scalar_local_post a m v Φ }}.
  Proof.
    iIntros (Ha Hm Hv) "Ha Hm Hentry [Hkind Hdata]".
    char_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_call_pointer _ _ _ _ Hm with "Hm"). iIntros "Hm".
    iPoseProof (wp_snakeeyes_unicode_kind with "Hentry Hkind") as "Hrun".
    iApply (wp_wand with "Hrun").
    iIntros (r) "[%Hr Hkind]". iSpecialize ("Hdata" with "Hkind").
    iApply (wp_int_eq _ _ _ (character_width n) 2); [done|done|]. iNext.
    rewrite /character_width. iEval (rewrite /character_type) in "Hdata".
    destruct (decide (n < 65536)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. char_jump. wps_bind.
      iApply wp_operand. iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_integer_cast _ _ _ _ _ Hv).
      { have Hlo : 0 ≤ n := proj1 (val_to_Z_in_range _ _ _ Hv).
        change (0 ≤ n ≤ 65535). lia. }
      iIntros (x Hx).
      iApply (wps_character_store _ _ _ _ _ _ _ _ _ _ Hm Hx with "Hm Hdata").
      iIntros "Hm Hresult". by iApply (wps_character_result with "Ha Hm Hresult").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. char_jump. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wps_character_store _ _ _ _ _ _ _ _ _ _ Hm Hv with "Hm Hdata").
      iIntros "Hm Hresult". by iApply (wps_character_result with "Ha Hm Hresult").
  Qed.
End Write.
