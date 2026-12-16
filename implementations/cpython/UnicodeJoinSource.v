From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload UnicodeClass UnicodeExtent UnicodeState
  UnicodeFlags UnicodeData CharKind UnicodeMaximum UnicodeJoinFrame UnicodeJoinProbe.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeWriteCode.
Require SnakeEyes.CPython.UnicodeCharCode SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope Z_scope.

(* The input may be a subclass with indirect storage. Its bytes
   exclude the separately managed trailing zero unit. *)
Record uj_input := UJInput {
  ui_count : nat; ui_class : storage_class; ui_bits : Z; ui_path : unicode_path;
  ui_share : Qp; ui_bytes : val
}.

Definition ui_length x := Z.of_nat (ui_count x).
Definition ui_payload p x := data_pointer p (ui_path x).
Definition ui_shape x :=
  flag_bit (ui_bits x) 6 = bool_to_Z (class_ascii (ui_class x)) ∧
  kind_bits (ui_bits x) = class_kind (ui_class x) ∧
  length (ui_bytes x) = payload_bytes (ui_class x) (ui_length x).

Section Source.
  Context `{!refinedcG Σ}.

  Definition uj_source p x :=
    (⌜ui_shape x⌝ ∗ unicode_length p (ui_length x) ∗ state_byte p (ui_bits x) ∗
      data_fields p (ui_bits x) (ui_path x) ∗ ui_payload p x ↦{ui_share x} ui_bytes x)%I.

  Definition uj_read_api e ascii kind :=
    (fntbl_entry (uj_length e) ContainerCode.impl_PyUnicode_GET_LENGTH ∗
      fntbl_entry (uj_max e) (UnicodeWriteCode.impl_PyUnicode_MAX_CHAR_VALUE ascii kind) ∗
      fntbl_entry ascii UnicodeDataCode.impl_snakeeyes_unicode_ascii ∗
      fntbl_entry kind UnicodeCharCode.impl_snakeeyes_unicode_kind)%I.

  Lemma uj_source_length api p x :
    fntbl_entry api ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    reads_size (uj_source p x) (call_ptr api p) (ui_length x).
  Proof.
    iIntros "Hfn".
    iPoseProof (read_PyUnicode_GET_LENGTH api p (ui_length x) with "Hfn") as "#Hread".
    iApply (uj_access with "[] Hread").
    iIntros "!> (%Hshape & Hlen & Hrest)". iFrame "Hlen". iIntros "Hlen". by iFrame.
  Qed.

  Lemma uj_source_limit e ascii kind p x :
    uj_read_api e ascii kind -∗
    uj_value (uj_source p x) (call_ptr (uj_max e) p) u32 (class_limit (ui_class x)).
  Proof.
    iIntros "(_ & #Hmax & #Hascii & #Hkind) !>" (Φ)
      "(%Hshape & Hlen & Hstate & Hrest) Hnext".
    have [Ha [Hk _]] := Hshape.
    iPoseProof (uj_maximum _ _ _ _ _ _ Ha Hk with "Hmax Hascii Hkind") as "#Hget".
    iApply ("Hget" with "Hstate"). iIntros (v Hv) "Hstate".
    iApply ("Hnext" with "[] [Hlen Hstate Hrest]"); first done. by iFrame.
  Qed.
End Source.
