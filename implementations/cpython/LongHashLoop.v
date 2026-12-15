From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import TruthOps IndexBounds LongValue LongFields LongLoop
  LongHashFrame LongHashValue LongHashOps.

Local Open Scope string_scope.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma wps_hash_test env casts f iv i (Φ : val -> iProp Σ) :
    lh_layout f -> val_to_Z iv i64 = Some i -> 0 <= i ->
    lh_i f ↦ iv -∗
    (∀ jv, ⌜val_to_Z jv i64 = Some (i - 1)%Z⌝ -∗ lh_i f ↦ jv -∗
      WPs Goto (if bool_decide (i - 1 < 0) then "#11" else "#12")
      {{ lh_blocks env casts f, Φ }}) -∗
    WPs Goto "#2" {{ lh_blocks env casts f, Φ }}.
  Proof.
    iIntros ((_ & Hi & _) Hiv Hlo) "Hi Hnext".
    lh_jump casts. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    lh_jump casts. iApply (wps_digit_predecrement _ _ _ _ _ _ Hi Hiv Hlo with "Hi").
    iIntros (jv Hj) "Hi". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hi Hj with "Hi"). iIntros "Hi". wp_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_order _ _ _ (i - 1) 0 false); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (i - 1 < 0)); by iApply ("Hnext" with "[] Hi").
  Qed.

  Lemma wps_hash_reduce env casts f xv x (Φ : val -> iProp Σ) :
    lh_layout f -> val_to_Z xv u64 = Some x ->
    lh_x f ↦ xv -∗
    (∀ u, ⌜val_to_Z u u64 = Some (reduce_hash x)⌝ -∗ lh_x f ↦ u -∗
      WPs Goto "#2" {{ lh_blocks env casts f, Φ }}) -∗
    WPs Goto (if bool_decide (x >= hash_modulus) then "#9" else "#10")
      {{ lh_blocks env casts f, Φ }}.
  Proof.
    iIntros ((_ & _ & Hx & _) Hxv) "Hx Hnext".
    rewrite /reduce_hash. case_bool_decide as Hcmp; lh_jump casts; last by iApply ("Hnext" with "[] Hx").
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx".
    iApply wp_right_operand. iApply wp_hash_modulus. iIntros (m Hm).
    iApply (wp_int_arithop _ _ _ _ x hash_modulus (x - hash_modulus)); [done|done|done| |].
    { have Hbound := val_to_Z_in_range _ _ _ Hxv.
      change (0 <= x <= 2^64 - 1) in Hbound. change (0 <= x - hash_modulus <= 2^64 - 1).
      rewrite /hash_modulus in Hcmp *. lia. }
    iIntros (r Hr). iNext.
    iPoseProof (forget_int _ _ _ _ Hx Hxv with "Hx") as "Hx".
    iApply (wps_store _ _ _ (IntOp u64) with "Hx");
      first exact (val_to_Z_length _ _ _ (val_to_of_Z _ _ _ _ Hr)).
    iIntros (_) "Hx". iApply ("Hnext" with "[] Hx"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Definition lh_work f p iv xv : iProp Σ :=
    (lh_v f ↦ val_of_loc p ∗ lh_i f ↦ iv ∗ lh_x f ↦ xv)%I.

  Lemma wps_hash_step env casts f p iv i xv x d (Φ : val -> iProp Σ) :
    lh_layout f -> val_to_Z iv i64 = Some i -> val_to_Z xv u64 = Some x ->
    0 <= x < hash_modulus -> digit_ok d ->
    lh_work f p iv xv -∗ digit_cell p i d -∗
    (∀ v, ⌜val_to_Z v u64 = Some (hash_digit x d)⌝ -∗
      lh_work f p iv v -∗ digit_cell p i d -∗
      WPs Goto "#2" {{ lh_blocks env casts f, Φ }}) -∗
    WPs Goto "#8" {{ lh_blocks env casts f, Φ }}.
  Proof.
    iIntros (Hl Hiv Hxv Hrange Hd) "(Ha & Hi & Hx) Hcell Hnext".
    pose proof Hl as (Ha & Hi & Hx & _).
    lh_jump casts. wps_bind.
    iApply (wp_rotate_hash _ _ _ _ Hx Hxv with "Hx"). iIntros (r Hr) "Hx".
    iPoseProof (forget_int _ _ _ _ Hx Hxv with "Hx") as "Hx".
    iApply (wps_store _ _ _ (IntOp u64) with "Hx"); first exact (val_to_Z_length _ _ _ Hr).
    iIntros (_) "Hx". wps_bind.
    iApply (wp_hash_sum _ _ _ _ _ _ _ _ _ _ Hx Ha Hi Hr Hiv Hrange Hd with "Hx Ha Hi Hcell").
    iIntros (u Hu) "Hx Ha Hi Hcell".
    iPoseProof (forget_int _ _ _ _ Hx Hr with "Hx") as "Hx".
    iApply (wps_store _ _ _ (IntOp u64) with "Hx"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (_) "Hx". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hx Hu with "Hx"). iIntros "Hx".
    iApply wp_right_operand. iApply wp_hash_modulus. iIntros (m Hm).
    iApply (wp_int_ge _ _ _ (rotate_hash x + d) hash_modulus); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    iPoseProof (wps_hash_reduce env casts f _ _ Φ Hl Hu with "Hx [Hnext Ha Hi Hcell]") as "Hreduce".
    { iIntros (v Hv) "Hx". by iApply ("Hnext" with "[] [$Ha $Hi $Hx] Hcell"). }
    by destruct (bool_decide (rotate_hash x + d >= hash_modulus)).
  Qed.

  (* x is the exact prefix value. Each iteration updates its residue
     and borrows exactly the high remaining digit. The last test
     decrements from zero and exits before trying to read index -1. *)
  Lemma wps_hash_loop env casts f p ds iv i xv x (Φ : val -> iProp Σ) :
    lh_layout f -> val_to_Z iv i64 = Some i -> i = Z.of_nat (length ds) ->
    val_to_Z xv u64 = Some (residue x) -> Forall digit_ok ds ->
    lh_work f p iv xv -∗ digit_cells p i ds -∗
    (∀ v, ⌜val_to_Z v u64 = Some (residue (magnitude x ds))⌝ -∗
      lh_v f ↦ val_of_loc p -∗ lh_i f ↦|it_layout i64| -∗ lh_x f ↦ v -∗
      digit_cells p i ds -∗ WPs Goto "#4" {{ lh_blocks env casts f, Φ }}) -∗
    WPs Goto "#2" {{ lh_blocks env casts f, Φ }}.
  Proof.
    revert iv i xv x. induction ds as [|d ds IH].
    all: intros iv i xv x Hl Hiv Hlen Hxv Hds;
      iIntros "(Ha & Hi & Hx) Hcells Hnext";
      iApply (wps_hash_test _ _ _ _ _ _ Hl Hiv ltac:(lia) with "Hi");
      iIntros (jv Hjv) "Hi".
    - rewrite bool_decide_true; last by simpl in Hlen; lia. lh_jump casts.
      iPoseProof (forget_int _ _ _ _ (proj1 (proj2 Hl)) Hjv with "Hi") as "Hi".
      by iApply ("Hnext" with "[] Ha Hi Hx Hcells").
    - have Hprev : (i - 1)%Z = Z.of_nat (length ds) by rewrite length_cons Nat2Z.inj_succ in Hlen; lia.
      rewrite bool_decide_false; last lia. lh_jump casts.
      apply Forall_cons in Hds as [Hd Htail]. iDestruct "Hcells" as "[Hcell Htail]".
      iApply (wps_hash_step _ _ _ _ _ _ _ _ _ _ Hl Hjv Hxv (residue_range _) Hd
        with "[$Ha $Hi $Hx] Hcell"). iIntros (u Hu) "Hwork Hcell".
      rewrite (hash_digit_step _ _ Hd) in Hu.
      iApply (IH _ _ _ _ Hl Hjv Hprev Hu Htail with "Hwork Htail").
      iIntros (v Hv) "Ha Hi Hx Htail".
      by iApply ("Hnext" with "[] Ha Hi Hx [$Hcell $Htail]").
  Qed.
End Loop.
