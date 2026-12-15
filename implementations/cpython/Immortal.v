From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Fields TruthOps Probe ReferenceCounts ReleaseCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* On this target the signed 32-bit narrowing of a zero-extended low
   word interprets its high bit as a sign. The separate sign-bit helper
   uses only unsigned shifts. The original signed helper remains available. *)
Definition narrow_count n :=
  if decide (n < immortal_threshold) then n else n - int_modulus u32.
Definition immortal n := bool_decide (immortal_threshold <= n).
Definition sign_bit n := Z.land (n ≫ 31) 1.

Lemma signed_immortal n :
  n ∈ u32 -> bool_decide (narrow_count n < 0) = immortal n.
Proof.
  intros [Hlo Hhi]. change (0 <= n) in Hlo. change (n <= 4294967295) in Hhi.
  rewrite /narrow_count /immortal /immortal_threshold.
  change (int_modulus u32) with 4294967296.
  apply bool_decide_ext. case_decide; lia.
Qed.

Lemma shifted_count n :
  n ∈ u32 -> n ≫ 31 = bool_to_Z (immortal n).
Proof.
  intros [Hlo Hhi]. change (0 <= n) in Hlo. change (n <= 4294967295) in Hhi.
  rewrite Z.shiftr_div_pow2; last done. change (2 ^ 31) with 2147483648.
  rewrite /immortal /immortal_threshold. case_bool_decide.
  - change (n / 2147483648 = 1). symmetry. apply Z.div_unique with (n - 2147483648); lia.
  - apply Z.div_small. lia.
Qed.

Lemma sign_bit_spec n :
  n ∈ u32 -> sign_bit n = bool_to_Z (bool_decide (narrow_count n < 0)).
Proof.
  intros Hn. rewrite /sign_bit (shifted_count n Hn) (signed_immortal n Hn).
  by destruct (immortal n).
Qed.

Lemma high_cast_unavailable σ v n result :
  val_to_Z v ssize_t = Some n -> immortal_threshold <= n ->
  ~ eval_un_op (CastOp (IntOp i32)) (IntOp ssize_t) σ v result.
Proof.
  intros Hv Hi. inversion 1; simplify_eq.
  revert select (val_of_Z _ _ _ = _).
  intros Hcast. apply val_of_Z_in_range in Hcast.
  destruct Hcast as [_ Hhi]. change (n <= 2147483647) in Hhi.
  rewrite /immortal_threshold in Hi. lia.
Qed.

Definition full_word p := p at{struct__object}ₗ "ob_refcnt".
Definition full_word_expr (a : loc) :=
  ((!{PtrOp} (Val a)) at{struct__object} "ob_refcnt")%E.

Lemma full_layout :
  ly_size struct__object = 16%nat /\
  offset_of (sl_members struct__object) "ob_refcnt" = Some 0%nat /\
  offset_of (sl_members struct__object) "ob_type" = Some 8%nat /\
  ly_size (it_layout ssize_t) = 8%nat.
Proof. done. Qed.

Section Word.
  Context `{!refinedcG Σ}.

  Definition full_count p n (q : Qp) : iProp Σ :=
    (loc_in_bounds p (ly_size struct__object) ∗
      ⌜has_layout_loc (full_word p) (it_layout ssize_t)⌝ ∗
      ∃ v, ⌜val_to_Z v ssize_t = Some n⌝ ∗ full_word p ↦{q} v)%I.

  Lemma read_count_address a p :
    has_layout_loc a void* -> loc_in_bounds p (ly_size struct__object) -∗
    reads_ptr (a ↦ val_of_loc p) (full_word_expr a) (full_word p).
  Proof.
    intros Ha. iIntros "#Hp !>" (Φ) "Ha HΦ". iPoseProof (read_local a p Ha) as "#Hlocal".
    rewrite /full_word_expr. wp_bind. iApply ("Hlocal" with "Ha"). iIntros "Ha".
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|by eexists|].
    iNext. by iApply "HΦ".
  Qed.

  Lemma wp_read_count a p n q (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ full_count p n q -∗
    (∀ v, ⌜val_to_Z v ssize_t = Some n⌝ -∗ a ↦ val_of_loc p -∗ full_count p n q -∗ Φ v) -∗
    WP (use{IntOp ssize_t} (full_word_expr a))%E {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha (#Hp & %Hlayout & Hcell) HΦ".
    iDestruct "Hcell" as (v Hv) "Hcell".
    iPoseProof (read_count_address a p Ha with "Hp") as "#Haddr". wp_bind.
    iApply ("Haddr" with "Ha"). iIntros "Ha".
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hcell". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("HΦ" with "[] Ha [Hcell]"); first done.
    iFrame "Hp". iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma wps_write_count a p n v n' s blocks Φ :
    has_layout_loc a void* -> val_to_Z v ssize_t = Some n' ->
    a ↦ val_of_loc p -∗ full_count p n 1 -∗
    (a ↦ val_of_loc p -∗ full_count p n' 1 -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (full_word_expr a <-{IntOp ssize_t} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha (#Hp & %Hlayout & Hcell) Hs".
    iDestruct "Hcell" as (old Hold) "Hcell".
    iPoseProof (read_count_address a p Ha with "Hp") as "#Haddr". wps_bind.
    iApply ("Haddr" with "Ha"). iIntros "Ha".
    iPoseProof (forget_int _ _ _ _ Hlayout Hold with "Hcell") as "Hcell".
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hcell"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (_) "Hcell". iApply ("Hs" with "Ha [Hcell]").
    iFrame "Hp". iSplit; first done. iExists v. by iFrame.
  Qed.

  Local Lemma wp_integer_operand src dst e (Φ : val -> iProp Σ) :
    WP e {{ v, WP UnOp (CastOp (IntOp dst)) (IntOp src) (Val v) {{ Φ }} }} -∗
    WP UnOp (CastOp (IntOp dst)) (IntOp src) e {{ Φ }}.
  Proof. iIntros "H". wp_bind. done. Qed.

  Definition tests_immortal api p n q :=
    reads_flag (full_count p n q) (call_ptr api p) (immortal n).

  Lemma wp_immortal_signed api p n q :
    n ∈ u32 -> n < immortal_threshold ->
    fntbl_entry api impl__Py_IsImmortal -∗ tests_immortal api p n q.
  Proof.
    intros Hrange Hn. iIntros "#Hfn !>" (Φ) "Hcount HΦ".
    iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_left_operand. iApply wp_integer_operand.
    iApply (wp_read_count a p n q _ Ha with "Ha Hcount"). iIntros (v Hv) "Ha Hcount".
    iApply (wp_integer_cast _ _ n); first done.
    { change (-2147483648 <= n <= 2147483647).
      destruct Hrange as [Hlo _]. change (0 <= n) in Hlo.
      rewrite /immortal_threshold in Hn. lia. }
    iIntros (r Hr).
    iApply (wp_order _ _ _ n 0 false); [done|done|]. iNext. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iApply ("HΦ" with "[] Hcount"). iPureIntro. rewrite i2v_bool_Some /immortal /=.
    destruct Hrange as [Hlo _]. change (0 <= n) in Hlo.
    by rewrite !bool_decide_false; try lia.
  Qed.

  Lemma wp_immortal_bit api p n q :
    n ∈ u32 -> fntbl_entry api impl_snakeeyes_immortal_bit -∗ tests_immortal api p n q.
  Proof.
    intros Hrange. iIntros "#Hfn !>" (Φ) "Hcount HΦ".
    have Hn : 0 <= n <= 4294967295 by exact Hrange.
    iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_integer_operand. iApply wp_left_operand. iApply wp_left_operand.
    iApply wp_integer_operand. iApply (wp_read_count _ _ _ _ _ Ha with "Ha Hcount").
    iIntros (v Hv) "Ha Hcount". iApply (wp_integer_cast _ _ n); first done.
    { change (0 <= n <= 18446744073709551615). lia. }
    iIntros (u Hu). wp_bind.
    iApply (wp_cast_int _ _ (i2v 31 u64) 31); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ n 31 (n ≫ 31)); [done|done|done| |].
    { split; [done|lia]. }
    iIntros (r Hr). iNext. have Hshift := val_to_of_Z _ _ _ _ Hr. wp_bind.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (n ≫ 31) 1 (sign_bit n)); [done|done|done|done|].
    iIntros (s Hs). iNext. have Hbit := val_to_of_Z _ _ _ _ Hs.
    rewrite (sign_bit_spec _ Hrange) (signed_immortal _ Hrange) in Hbit.
    iApply (wp_integer_cast _ _ _ _ _ Hbit); first apply bool_to_Z_elem_of_int_type.
    iIntros (flag Hflag). iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("HΦ" with "[] Hcount").
  Qed.
End Word.
