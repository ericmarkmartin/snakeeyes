From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass UnicodeMaximum
  FromWideWord FromWideShortcut FromWideEntry.

Local Open Scope Z_scope.

Definition fw_class s := storage_for (wide_peak s).
Definition fw_width s := class_width (fw_class s).
Definition fw_fit width c := c ∈ i32 ∧ c ∈ unit_type width.

(* These facts justify both narrowing casts, including for code point
   zero inside a longer counted input. *)
Lemma fw_fits s : valid_text s -> Forall (fw_fit (fw_width s)) s.
Proof.
  intros Hs. have [[_ Hmax] Hle] := wide_peak_bound _ Hs.
  have Hlim : wide_peak s ≤ class_limit (fw_class s).
  { rewrite /fw_class /storage_for. repeat case_decide; simpl; lia. }
  apply Forall_forall. intros c Hin.
  apply Forall_forall with (x := c) in Hle; last done.
  unfold valid_text in Hs. apply Forall_forall with (x := c) in Hs; last done.
  unfold codepoint in Hs. split.
  - change (-2147483648 ≤ c ≤ 2147483647). lia.
  - apply class_fits. lia.
Qed.

Lemma fw_positive s : fw_regular s -> 0 < character_count s.
Proof. destruct s; first done. rewrite /character_count length_cons. lia. Qed.

(* The singleton shortcut and the storage test agree on every valid
   input. The call to unicode_result can never switch to a cache entry. *)
Lemma fw_uncached s :
  fw_regular s -> valid_text s -> character_count s = 1 -> unit_kind (fw_width s) ≠ 1.
Proof.
  destruct s as [|c s]; first done.
  intros Hreg Hvalid Hlen. have -> : s = [].
  { apply nil_length_inv. rewrite /character_count length_cons in Hlen. lia. }
  inversion Hvalid as [|? ? Hc _]; subst.
  rewrite /fw_regular /fw_hit (as_word_identity _ Hc) bool_decide_true in Hreg; last done.
  have Hlarge : 256 ≤ c.
  { destruct (decide (c < 256)); last lia. by rewrite bool_decide_true in Hreg. }
  rewrite /fw_width /fw_class /storage_for /=. repeat case_decide; done || lia.
Qed.

Lemma fw_copy_size s :
  fw_regular s -> character_count s ≤ allocation_limit (fw_class s) ->
  fw_width s = LongWidth ->
  (character_count s * 4) ∈ i64 ∧ (character_count s * 4) ∈ u64.
Proof.
  intros Hreg Hlim Hwidth. have Hn := fw_positive _ Hreg.
  have [_ [Hfit _]] := allocation_fits _ _ Hn Hlim.
  change (class_width (fw_class s) = LongWidth) in Hwidth.
  rewrite /class_kind Hwidth in Hfit.
  change (-2^63 ≤ (character_count s + 1) * 4 ≤ 2^63-1) in Hfit.
  change (-2^63 ≤ character_count s * 4 ≤ 2^63-1 ∧ 0 ≤ character_count s * 4 ≤ 2^64-1).
  lia.
Qed.
