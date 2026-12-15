From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Search.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Probe IndexBounds UnsignedIndex LongHashBits
  SearchFrame IterSearchFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* The abstract index counts all mismatches, even across multiple wraps.
   The concrete signed local holds its low 64 bits. *)
Definition index_word n :=
  if bool_decide (2^63 <= as_size_t n) then as_size_t n - 2^64 else as_size_t n.

Lemma index_word_range n : index_word n ∈ i64.
Proof.
  change (-9223372036854775808 <= index_word n <= 9223372036854775807).
  have H : 0 <= as_size_t n < 2^64 by apply Z.mod_pos_bound.
  rewrite /index_word. case_bool_decide; lia.
Qed.

Lemma index_word_exact n : 0 <= n <= max_int i64 -> index_word n = n.
Proof.
  intros [Hn Hm]. apply signed_hash_decode. split; last done.
  change (-9223372036854775808 <= n). lia.
Qed.

Lemma index_word_unsigned n : as_size_t (index_word n) = as_size_t n.
Proof.
  have H : 0 <= as_size_t n < 2^64 by apply Z.mod_pos_bound.
  rewrite /index_word. case_bool_decide.
  - change ((as_size_t n - 2^64) mod 2^64 = as_size_t n).
    symmetry. apply Z.mod_unique with (-1); lia.
  - by apply Z.mod_small.
Qed.

Definition wrap_flag n := bool_decide (n > max_int i64).

Lemma update_wrap_flag n :
  0 <= n ->
  wrap_flag (n+1) = if bool_decide (index_word n = max_int i64)
                    then true else wrap_flag n.
Proof.
  intros Hn. rewrite /wrap_flag. repeat case_bool_decide; try done; try lia;
    have Hword := index_word_exact n ltac:(lia); lia.
Qed.

Definition scan_valid op n :=
  counter_valid (max_int i64) op n /\ (op = Contains -> n = 0).

Lemma scan_valid_initial op : scan_valid op 0.
Proof. repeat split; done. Qed.

Lemma index_word_succ n :
  (as_size_t n + 1) mod int_modulus u64 = as_size_t (index_word (n+1)).
Proof.
  rewrite index_word_unsigned /as_size_t. apply Z.add_mod_idemp_l. done.
Qed.

Section Counter.
  Context `{!refinedcG Σ}.

  Definition counter_word f n : iProp Σ :=
    (∃ v, ⌜val_to_Z v i64 = Some (index_word n)⌝ ∗ sc_n f ↦ v)%I.

  Definition scan_counter f op n : iProp Σ :=
    (⌜scan_valid op n⌝ ∗ sc_op f ↦ i2v (search_opcode op) i32 ∗
     sc_wrapped f ↦ i2v (bool_to_Z (wrap_flag n)) i32 ∗ counter_word f n)%I.

  Definition closed_counter f : iProp Σ :=
    (sc_op f ↦|it_layout i32| ∗ sc_wrapped f ↦|it_layout i32|)%I.

  Lemma close_counter f op n :
    scan_layout f -> scan_counter f op n -∗ closed_counter f ∗ sc_n f ↦|it_layout i64|.
  Proof.
    iIntros ([_ [_ [Ho [_ [Hw [_ [Hn _]]]]]]]) "(_ & Ho & Hw & Hn)".
    iDestruct "Hn" as (v Hv) "Hn".
    iPoseProof (forget_int _ _ _ _ Ho (search_opcode_bytes op) with "Ho") as "Ho".
    iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn". iFrame.
    by destruct (wrap_flag n).
  Qed.

  Lemma wp_add_index_word v n (Φ : val -> iProp Σ) :
    val_to_Z v i64 = Some (index_word n) ->
    (∀ r, ⌜val_to_Z r i64 = Some (index_word (n+1))⌝ -∗ Φ r) -∗
    WP BinOp AddOp (IntOp u64) (IntOp u64) (Val v) (Val (i2v 1 u64)) {{ Φ }}.
  Proof.
    iIntros (Hv) "HΦ".
    have Hu := unsigned_index_bytes _ _ Hv. rewrite index_word_unsigned in Hu.
    have Hrange : (as_size_t n + 1) mod int_modulus u64 ∈ u64 by apply int_modulus_mod_in_range.
    destruct (val_of_Z_is_Some None _ _ Hrange) as [r Hr].
    iApply (wp_binop_det_pure r); last first.
    { iNext. iApply "HΦ". iPureIntro. apply signed_hash_bytes; first apply index_word_range.
      rewrite -index_word_succ. by eapply val_to_of_Z. }
    have Hone : val_to_Z (i2v 1 u64) u64 = Some 1 by done.
    intros σ result. split.
    - inversion 1; simplify_eq/=. congruence.
    - intros ->. eapply ArithOpII; [done|exact Hu| |exact Hr]. done.
  Qed.

  Lemma wps_wrap_increment env f n Φ :
    has_layout_loc (sc_n f) (it_layout i64) ->
    counter_word f n -∗
    (counter_word f (n+1) -∗ WPs Goto "#12" {{ scan_blocks env UnsignedIncrement f, Φ }}) -∗
    WPs Goto "#14" {{ scan_blocks env UnsignedIncrement f, Φ }}.
  Proof.
    iIntros (Ha) "Hn HΦ". iDestruct "Hn" as (v Hv) "Hn".
    have Hu := unsigned_index_bytes _ _ Hv.
    iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    wp_bind. iApply (wp_int_local _ u64 _ _ _ Ha Hu with "Hn"). iIntros "Hn".
    wp_bind. iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply (wp_add_index_word _ _ _ Hv). iIntros (r Hr).
    iPoseProof (forget_int _ _ _ _ Ha Hv with "Hn") as "Hn".
    wps_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ (IntOp u64) with "Hn"); first exact (val_to_Z_length _ _ _ Hr).
    iIntros (_) "Hn". iApply "HΦ". iExists r. by iFrame.
  Qed.

  Lemma wps_count_increment env mode f n Φ :
    has_layout_loc (sc_n f) (it_layout i64) -> 0 <= n < max_int i64 ->
    counter_word f n -∗
    (counter_word f (n+1) -∗ WPs Goto "#19" {{ scan_blocks env mode f, Φ }}) -∗
    WPs Goto "#23" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros (Ha Hn) "Hn HΦ". iDestruct "Hn" as (v Hv) "Hn".
    rewrite (index_word_exact n ltac:(lia)) in Hv.
    scan_jump mode. wps_bind. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Hn"). iIntros "Hn".
    wp_bind. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ n 1 (n+1)); [done|done|done| |].
    { have [Hlo _] := val_to_Z_in_range _ _ _ Hv. change (n + 1 ∈ i64). split; lia. }
    iIntros (r Hr). iNext. have Hnext := val_to_of_Z _ _ _ _ Hr.
    iPoseProof (forget_int _ _ _ _ Ha Hv with "Hn") as "Hn".
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hnext).
    iIntros (_) "Hn". iApply "HΦ". iExists r. iFrame. iPureIntro.
    by rewrite (index_word_exact (n+1) ltac:(lia)).
  Qed.

  Lemma wps_begin_counter env mode f op Φ :
    sc_op f ↦ i2v (search_opcode op) i32 -∗ sc_wrapped f ↦|it_layout i32| -∗
    sc_n f ↦|it_layout i64| -∗
    (scan_counter f op 0 -∗ WPs Goto "#3" {{ scan_blocks env mode f, Φ }}) -∗
    WPs Goto "#2" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros "Hop Hw Hn HΦ". scan_jump mode.
    iApply (wps_store _ _ _ (IntOp i32) with "Hw"); first done. iIntros (_) "Hw".
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first done. iIntros (_) "Hn".
    iApply "HΦ". iSplit; first by iPureIntro; apply scan_valid_initial.
    iFrame "Hop". iSplitL "Hw"; first done. iExists (i2v 0 i64). by iFrame.
  Qed.
End Counter.
