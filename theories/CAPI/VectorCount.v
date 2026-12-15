From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import VectorArguments.
From SnakeEyes.Iris Require Import Contract VectorCount.
From SnakeEyes.CAPI Require Import Binding.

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

Definition encoded_count (v : val) n saved :=
  Z.of_nat n < offset_bit ∧ val_to_Z v size_t = Some (encode_count (Z.of_nat n) saved).

Section Count.
  Context `{!refinedcG Σ}.

  Definition count_entry (api : loc) : binding Σ val nat :=
    caesium_binding (λ v, Call (Val api) [Val v])
      (λ r n, val_to_Z r ssize_t = Some (Z.of_nat n)).

  (* Every size_t bit pattern has a unique count and offset flag, so
     the logical and raw-word specifications cover the same calls. *)
  Theorem nargs_api_equiv api : nargs_api api ⊣⊢ nargs_spec encoded_count (count_entry api).
  Proof.
    iSplit.
    - iIntros "#H !>" (v n saved [Hn Hv]).
      iPoseProof ("H" $! v _ with "[]") as "Hcall"; first by iPureIntro; exact Hv.
      iApply (wp_wand with "Hcall"). iIntros (r Hr).
      rewrite (proj1 (count_inverse (Z.of_nat n) saved ltac:(lia))) in Hr.
      iExists n. done.
    - iIntros "#H !>" (v raw Hv).
      have [Hlo Hhi] := nargs_range raw.
      have Hnat : Z.of_nat (Z.to_nat (nargs raw)) = nargs raw by apply Z2Nat.id.
      have Hcount : encoded_count v (Z.to_nat (nargs raw)) (saved_slot raw).
      { rewrite /encoded_count Hnat (count_representation raw (val_to_Z_in_range _ _ _ Hv)).
        change (nargs raw ≤ offset_bit - 1) in Hhi. split; [lia|done]. }
      iPoseProof ("H" $! v _ _ with "[]") as "Hcall"; first by iPureIntro; exact Hcount.
      iApply (wp_wand with "Hcall"). iIntros (r) "Hpost".
      iDestruct "Hpost" as (n Hr) "->". by rewrite Hnat in Hr.
  Qed.

  Lemma wp_count_split {Id} api v saved (a : vector_args Id) :
    encoded_count v (positional_count a) saved ->
    nargs_api api -∗ WP Call (Val api) [Val v] {{ r, ∃ n,
      ⌜val_to_Z r ssize_t = Some (Z.of_nat n) ∧
        decode_vector n (vector_values a) (vector_keys a) = Some a⌝ }}.
  Proof.
    intros Hv. rewrite nargs_api_equiv. iIntros "H".
    iPoseProof (run_count_parameters encoded_count (count_entry api) v saved a Hv with "H") as "H".
    iApply (wp_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (n Hr) "%Hdecode". by iExists n.
  Qed.
End Count.
