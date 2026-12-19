From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UTF8Tag.

Local Open Scope Z_scope.

Inductive ue_width := UE1 | UE2 | UE3 | UE4.

Definition ue_form (c : Z) :=
  if c <? 128 then UE1 else if c <? 2048 then UE2 else if c <? 65536 then UE3 else UE4.

(* Each component describes one source expression in the scalar
   scanner. The continuation mask is applied after the shift. *)
Inductive ue_part := UEPlain | UELead (marker shift : Z) | UETail (shift : Z).

Definition ue_parts width :=
  match width with
  | UE1 => [UEPlain]
  | UE2 => [UELead 192 6; UETail 0]
  | UE3 => [UELead 224 12; UETail 6; UETail 0]
  | UE4 => [UELead 240 18; UETail 12; UETail 6; UETail 0]
  end.

Definition ue_count w := length (ue_parts w).
Definition ue_octet c part :=
  match part with
  | UEPlain => c
  | UELead marker shift => Z.lor marker (c ≫ shift)
  | UETail shift => Z.lor 128 (Z.land (c ≫ shift) 63)
  end.

Definition ue_valid_part part :=
  match part with
  | UEPlain => True
  | UELead marker shift => 0 ≤ marker ≤ 240 ∧ 0 ≤ shift < 32
  | UETail shift => 0 ≤ shift < 32
  end.

Lemma ue_parts_valid w : Forall ue_valid_part (ue_parts w).
Proof. destruct w; repeat constructor; done. Qed.

Lemma ue_count_range w : (1 ≤ ue_count w ≤ 4)%nat.
Proof. destruct w; unfold ue_count; simpl; lia. Qed.

Lemma ue_encoding c :
  codepoint c -> ue_octet c <$> ue_parts (ue_form c) = utf8_char c.
Proof.
  intros Hc. change (0 ≤ c ≤ 1114111) in Hc. rewrite /ue_form /utf8_char.
  destruct (Z.ltb_spec c 128); first done.
  destruct (Z.ltb_spec c 2048).
  - rewrite /ue_parts !fmap_cons fmap_nil /ue_octet Z.shiftr_0_r utf8_continuation.
    rewrite Z.shiftr_div_pow2 // (utf8_tag _ _ 6) //.
    change (2^6) with 64. lia.
  - destruct (Z.ltb_spec c 65536).
    + rewrite /ue_parts !fmap_cons fmap_nil /ue_octet Z.shiftr_0_r !utf8_continuation.
      rewrite !Z.shiftr_div_pow2 // (utf8_tag _ _ 5) //.
      change (2^12) with 4096. change (2^5) with 32. lia.
    + rewrite /ue_parts !fmap_cons fmap_nil /ue_octet Z.shiftr_0_r !utf8_continuation.
      rewrite !Z.shiftr_div_pow2 // (utf8_tag _ _ 4) //.
      change (2^18) with 262144. change (2^4) with 16. lia.
Qed.
