From caesium Require Import proofmode.

(* The Limited API exposes the count projection as an actual function.
   The high bit describes available scratch space. It never contributes
   to the positional count, which must fit in a signed Py_ssize_t. *)
Definition offset_bit : Z := 2 ^ 63.
Definition nargs raw := Z.land raw (Z.ones 63).
Definition saved_slot raw := bool_decide (offset_bit ≤ raw).
Definition encode_count (n : Z) (offset : bool) :=
  if offset then n + offset_bit else n.

Lemma nargs_range raw : 0 ≤ nargs raw ≤ max_int ssize_t.
Proof.
  rewrite /nargs Z.land_ones; last done.
  change (0 ≤ raw mod (2^63) ≤ 2^63 - 1).
  have H := Z.mod_pos_bound raw (2^63) ltac:(done). lia.
Qed.

Lemma count_inverse n offset :
  0 ≤ n < offset_bit ->
  nargs (encode_count n offset) = n ∧ saved_slot (encode_count n offset) = offset.
Proof.
  intros Hn. rewrite /nargs /saved_slot /encode_count Z.land_ones; last done.
  fold offset_bit. destruct offset; split.
  - replace (n + offset_bit) with (n + 1 * offset_bit) by lia.
    rewrite Z.mod_add; last done. by apply Z.mod_small.
  - by rewrite bool_decide_true; last lia.
  - by apply Z.mod_small.
  - by rewrite bool_decide_false; last lia.
Qed.

Lemma count_representation raw :
  raw ∈ size_t -> encode_count (nargs raw) (saved_slot raw) = raw.
Proof.
  intros Hraw. change (0 ≤ raw ≤ 2 * offset_bit - 1) in Hraw.
  rewrite /nargs /saved_slot /encode_count Z.land_ones; last done.
  fold offset_bit. case_bool_decide.
  - replace (raw mod offset_bit) with ((raw - offset_bit) mod offset_bit).
    + rewrite Z.mod_small; lia.
    + replace (raw - offset_bit) with (raw + (-1) * offset_bit) by lia.
      by rewrite Z.mod_add.
  - apply Z.mod_small. lia.
Qed.

Definition nargs_api `{!refinedcG Σ} (api : loc) : iProp Σ :=
  (□ ∀ v raw, ⌜val_to_Z v size_t = Some raw⌝ -∗
    WP Call (Val api) [Val v] {{ r, ⌜val_to_Z r ssize_t = Some (nargs raw)⌝ }})%I.
