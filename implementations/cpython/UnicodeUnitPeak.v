From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeMaximum UnicodeUnit UCS4Input
  FromWideWord FromWideClass.

Local Open Scope Z_scope.

Definition uu_native width s := valid_text s ∧ Forall (λ c, c ∈ unit_type width) s.

Lemma uu_peak_le s m : 0 ≤ m -> (wide_peak s ≤ m ↔ Forall (λ c, c ≤ m) s).
Proof.
  intros Hm. induction s as [|c s IH].
  - split; [constructor|done].
  - cbn [wide_peak]. rewrite Forall_cons -IH. lia.
Qed.

Lemma uu_class_fits s :
  valid_text s -> Forall (λ c, 0 ≤ c ≤ class_limit (fw_class s)) s.
Proof.
  intros Hs. have [[_ Hmax] Hle] := wide_peak_bound _ Hs.
  have Hlim : wide_peak s ≤ class_limit (fw_class s).
  { rewrite /fw_class /storage_for. repeat case_decide; simpl; lia. }
  apply Forall_forall. intros c Hin.
  apply Forall_forall with (x := c) in Hle; last done.
  unfold valid_text in Hs. apply Forall_forall with (x := c) in Hs; last done.
  unfold codepoint in Hs. lia.
Qed.

(* The largest representable element of the selected storage class
   still fits in the scanner's original width. CPython saves it in
   exactly that width before passing it back as Py_UCS4. *)
Lemma uu_limit_fits width s :
  uu_native width s -> class_limit (fw_class s) ∈ unit_type width.
Proof.
  intros [_ Hs]. destruct width.
  - have H : wide_peak s ≤ 255.
    { apply uu_peak_le; first done. eapply Forall_impl; [exact Hs|].
      intros x Hx. change (0 ≤ x ≤ 255) in Hx. lia. }
    rewrite /fw_class /storage_for. repeat case_decide; done || lia.
  - have H : wide_peak s ≤ 65535.
    { apply uu_peak_le; first done. eapply Forall_impl; [exact Hs|].
      intros x Hx. change (0 ≤ x ≤ 65535) in Hx. lia. }
    rewrite /fw_class /storage_for. repeat case_decide; done || lia.
  - by destruct (fw_class s).
Qed.

Section Peak.
  Context `{!refinedcG Σ}.

  Definition uu_scan api d q width s :=
    (WP call_pair api d (source_at d width (length s))
      {{ v, ⌜val_to_Z v u32 = Some (class_limit (fw_class s))⌝ ∗
        d ↦{q} native_units width s }})%I.
End Peak.
