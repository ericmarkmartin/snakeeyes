From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import UnicodeWriteCode UnicodeDataCode UnicodeCharCode
  UnicodeClass UnicodeUnit UnicodeState UnicodeFlags UnicodeInline CharKind UnicodeFetch.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition class_limit c :=
  match c with
  | CompactASCII => 127 | CompactLatin => 255
  | CompactBMP => 65535 | CompactWide => 1114111
  end.

Lemma class_fits c n :
  0 ≤ n ≤ class_limit c -> n ∈ unit_type (class_width c).
Proof.
  destruct c; try done.
  - change (0 ≤ n ≤ 127 -> 0 ≤ n ≤ 255). lia.
  - change (0 ≤ n ≤ 1114111 -> 0 ≤ n ≤ 4294967295). lia.
Qed.

Section Maximum.
  Context `{!refinedcG Σ}.

  (* The representable limit belongs to the storage class. A compact
     one-byte record can use either the ASCII or Latin-1 limit. *)
  Theorem wp_PyUnicode_MAX_CHAR_VALUE_from api ascii kind p n c (P : iProp Σ) :
    flag_bit n 6 = bool_to_Z (class_ascii c) -> kind_bits n = class_kind c ->
    state_access p n P -∗
    fntbl_entry api (impl_PyUnicode_MAX_CHAR_VALUE ascii kind) -∗
    fntbl_entry ascii impl_snakeeyes_unicode_ascii -∗
    fntbl_entry kind impl_snakeeyes_unicode_kind -∗ P -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v u32 = Some (class_limit c)⌝ ∗ P }}.
  Proof.
    iIntros (Hascii Hkind) "#Hloan Hfn Hascii Hkind Hstate".
    iApply (wp_one_local_layout (it_layout i32) "op" "kind" with "Hfn"); [done|done|done|].
    iIntros (a k Ha) "Ha Hk".
    iPoseProof (wp_snakeeyes_unicode_ascii_from with "Hloan Hascii Hstate") as "Htest". rewrite Hascii.
    read_jump. iApply (wps_unicode_flag _ _ _ _ _ _ _ _ _ _ Ha with "Ha Htest").
    iIntros "Ha Hstate". destruct (class_ascii c) eqn:Hx.
    - read_jump. iApply wps_return.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame. by destruct c.
    - read_jump. read_jump. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp_kind_state_from with "Hloan Hkind Hstate") as "Hread". rewrite Hkind.
      iApply (wp_wand with "Hread"). iIntros (v) "[%Hv Hstate]".
      iApply (wps_store _ _ _ (IntOp i32) with "Hk"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hk) "Hk". iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wps_kind_eq _ _ _ 1 _ _ _ _ _ Hk Hv with "Hk"); first done. iIntros "Hk".
      destruct c; first done.
      + read_jump. iDestruct (forget_int _ _ _ _ Hk Hv with "Hk") as "Hk".
        iApply wps_return. by iFrame.
      + read_jump. read_jump.
        iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Hk Hv with "Hk"); first done. iIntros "Hk".
        read_jump. iDestruct (forget_int _ _ _ _ Hk Hv with "Hk") as "Hk".
        iApply wps_return. by iFrame.
      + read_jump. read_jump.
        iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Hk Hv with "Hk"); first done. iIntros "Hk".
        read_jump. read_jump. iDestruct (forget_int _ _ _ _ Hk Hv with "Hk") as "Hk".
        iApply wps_return. by iFrame.
  Qed.

  Theorem wp_PyUnicode_MAX_CHAR_VALUE api ascii kind p n c :
    flag_bit n 6 = bool_to_Z (class_ascii c) -> kind_bits n = class_kind c ->
    fntbl_entry api (impl_PyUnicode_MAX_CHAR_VALUE ascii kind) -∗
    fntbl_entry ascii impl_snakeeyes_unicode_ascii -∗
    fntbl_entry kind impl_snakeeyes_unicode_kind -∗ state_byte p n -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v u32 = Some (class_limit c)⌝ ∗ state_byte p n }}.
  Proof.
    iIntros (Hascii Hkind) "Hfn Hascii Hkind Hstate".
    iApply (wp_PyUnicode_MAX_CHAR_VALUE_from _ _ _ _ _ _ _ Hascii Hkind
      with "[] Hfn Hascii Hkind Hstate"). iApply state_access_byte.
  Qed.
End Maximum.
