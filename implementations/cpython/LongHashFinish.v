From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import HashInteger.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import TruthOps IndexBounds LongHashCode
  LongHashBits LongHashFrame.

Local Open Scope string_scope.

Definition lh_done (compact : bool) := if compact then "#14" else "#5".

Definition lh_guard f (compact : bool) :=
  (if{IntOp i32, Some (lh_done compact)}:
    BinOp (EqOp i32) (IntOp u64) (IntOp u64) (use{IntOp u64} (Val (lh_x f)))
      (i2v 18446744073709551615 u64)
   then Goto (if compact then "#15" else "#6")
   else Goto (if compact then "#16" else "#7"))%E.

Definition signed_word_supported casts n :=
  match casts with
  | NumericCasts => 0 <= n
  | WordViews => True
  end.

Section Finish.
  Context `{!refinedcG Σ}.

  Definition lh_views env casts : iProp Σ :=
    match casts with
    | NumericCasts => emp
    | WordViews => fntbl_entry (lh_signed env) impl_snakeeyes_signed ∗
                   fntbl_entry (lh_word env) impl_snakeeyes_word
    end%I.

  Global Instance lh_views_persistent env casts : Persistent (lh_views env casts).
  Proof. destruct casts; rewrite /lh_views; apply _. Qed.

  Lemma wps_hash_return env casts f compact xv n (Φ : val -> iProp Σ) :
    lh_layout f -> signed_word_supported casts n ->
    n ∈ i64 -> val_to_Z xv u64 = Some (as_size_t n) ->
    lh_views env casts -∗ lh_x f ↦ xv -∗
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ lh_x f ↦|it_layout u64| -∗ Φ v) -∗
    WPs Goto (lh_done compact) {{ lh_blocks env casts f, Φ }}.
  Proof.
    iIntros ((_ & _ & Hx & _) Hpos Hn Hxv) "Hviews Hx Hnext".
    destruct casts; (iApply wps_goto; [destruct compact; reflexivity|iNext]);
      rewrite /subst_stmt /subst_l /subst /=; wps_bind.
    - iApply wp_operand.
      iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx".
      iPoseProof (forget_int _ _ _ _ Hx Hxv with "Hx") as "Hx".
      have Heq : as_size_t n = n.
      { apply Z.mod_small. change (0 <= n < 2^64).
        change (0 <= n) in Hpos. change (-(2^63) <= n <= 2^63 - 1) in Hn. lia. }
      rewrite Heq in Hxv. iApply (wp_integer_cast _ _ n); [done|done|].
      iIntros (v Hv). iApply wps_return. by iApply ("Hnext" with "[] Hx").
    - iDestruct "Hviews" as "[#Hsigned _]".
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx".
      iApply (wp_snakeeyes_signed _ _ _ _ Hn Hxv with "Hsigned"). iIntros (Hr).
      iApply wps_return. iPoseProof (forget_int _ _ _ _ Hx Hxv with "Hx") as "Hx".
      by iApply ("Hnext" with "[] Hx").
  Qed.

  (* Both exits use unsigned comparison with the all-ones word and
     replace that word with the representation of -2. *)
  Lemma wps_hash_reserve env casts f compact v n (Φ : val -> iProp Σ) :
    lh_layout f -> signed_word_supported casts n ->
    n ∈ i64 -> val_to_Z v u64 = Some (as_size_t n) ->
    lh_views env casts -∗ lh_x f ↦|it_layout u64| -∗
    (∀ r, ⌜val_to_Z r i64 = Some (reserve_error n)⌝ -∗ lh_x f ↦|it_layout u64| -∗ Φ r) -∗
    WPs (Val (lh_x f) <-{IntOp u64} Val v; lh_guard f compact)
      {{ lh_blocks env casts f, Φ }}.
  Proof.
    iIntros (Hl Hpos Hn Hv) "Hviews Hx Hnext".
    iApply (wps_store _ _ _ (IntOp u64) with "Hx"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hx) "Hx". rewrite /lh_guard. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hx Hv with "Hx"). iIntros "Hx".
    iApply (wp_int_eq _ _ _ (as_size_t n) 18446744073709551615); [done|done|]. iNext.
    destruct (Z.eq_dec n (-1)) as [->|Hother].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_goto _ _ _ (Val (lh_x f) <-{IntOp u64} i2v 18446744073709551614 u64;
        Goto (lh_done compact))%E); first by destruct compact, casts.
      iNext. iPoseProof (forget_int _ _ _ _ Hx Hv with "Hx") as "Hx".
      iApply (wps_store _ _ _ (IntOp u64) with "Hx"); first done. iIntros (_) "Hx".
      have Hneg : signed_word_supported casts (-2).
      { destruct casts; [change (0 <= -1) in Hpos; lia|done]. }
      by iApply (wps_hash_return _ _ _ _ _ (-2) _ Hl Hneg with "Hviews Hx Hnext").
    - rewrite bool_decide_false; last by rewrite (hash_error_word _ Hn).
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ (Goto (lh_done compact))); first by destruct compact, casts.
      iNext. rewrite /reserve_error (proj2 (Z.eqb_neq _ _) Hother).
      by iApply (wps_hash_return _ _ _ _ _ _ _ Hl Hpos Hn Hv with "Hviews Hx Hnext").
  Qed.
End Finish.
