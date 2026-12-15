From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import Probe TruthOps IndexBounds BufferVectors.

Local Open Scope Z_scope.

(* CPython uses signed int indices in each of the geometry loops.
   The ascending loop stops at nd and the descending loop at -1. *)
Definition axis_delta (up : bool) : Z := if up then 1 else -1.
Definition axis_position (up : bool) nd (left : nat) :=
  if up then nd - Z.of_nat left else Z.of_nat left - 1.

Lemma axis_position_start order n :
  axis_start order n = axis_position (Z.eqb order f_order) (Z.of_nat n) n.
Proof. rewrite /axis_start /axis_position. destruct (Z.eqb order f_order); lia. Qed.

Lemma axis_position_next up n left i :
  i = axis_position up n (S left) -> i + axis_delta up = axis_position up n left.
Proof. rewrite /axis_position /axis_delta Nat2Z.inj_succ. destruct up; lia. Qed.

Lemma step_in_range up n left i :
  n ∈ i32 -> i ∈ i32 -> i = axis_position up n (S left) -> (i + axis_delta up) ∈ i32.
Proof.
  intros Hn Hi. rewrite /axis_position /axis_delta Nat2Z.inj_succ.
  change (-(2^31) <= n <= 2^31-1) in Hn. change (-(2^31) <= i <= 2^31-1) in Hi.
  destruct up; intros Hpos; split; change (min_int i32) with (-(2^31));
    change (max_int i32) with (2^31 - 1); lia.
Qed.

Definition axis_guard (up : bool) (k : loc) (nd : expr) :=
  if up then BinOp (LtOp i32) (IntOp i32) (IntOp i32) (use{IntOp i32} (Val k))%E nd
  else BinOp (GeOp i32) (IntOp i32) (IntOp i32) (use{IntOp i32} (Val k))%E (i2v 0 i32).

Definition axis_increment (up : bool) (k : loc) :=
  BinOp (if up then AddOp else SubOp) (IntOp i32) (IntOp i32)
    (use{IntOp i32} (Val k))%E (i2v 1 i32).

Section Axis.
  Context `{!refinedcG Σ}.

  Definition reads_dim (P : iProp Σ) e n : iProp Σ :=
    (□ ∀ Φ : val -> iProp Σ, P -∗
      (∀ v, ⌜val_to_Z v i32 = Some n⌝ -∗ P -∗ Φ v) -∗ WP e {{ Φ }})%I.

  Lemma read_dim_local a v n :
    has_layout_loc a (it_layout i32) -> val_to_Z v i32 = Some n ->
    ⊢ reads_dim (a ↦ v) (use{IntOp i32} (Val a))%E n.
  Proof.
    iIntros (Ha Hv) "!>". iIntros (Φ) "Ha HΦ".
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    by iApply ("HΦ" with "[] Ha").
  Qed.

  Lemma read_axis_guard up k kv i P e nd left :
    has_layout_loc k (it_layout i32) -> val_to_Z kv i32 = Some i ->
    i = axis_position up nd left ->
    reads_dim P e nd -∗
    reads_flag (k ↦ kv ∗ P) (axis_guard up k e) (bool_decide (left <> 0%nat)).
  Proof.
    iIntros (Hk Hkv Hpos) "#Hdim !>". iIntros (Φ) "[Hk HP] HΦ".
    destruct up; simpl in Hpos; rewrite /axis_guard; iApply wp_left_operand;
      iApply (wp_int_local _ _ _ _ _ Hk Hkv with "Hk"); iIntros "Hk".
    - wp_bind. iApply ("Hdim" with "HP"). iIntros (v Hv) "HP".
      iApply (wp_order _ _ _ i nd false); [done|done|]. iNext.
      iApply ("HΦ" with "[] [$Hk $HP]"). iPureIntro. rewrite i2v_bool_Some.
      do 2 f_equal. apply bool_decide_ext. lia.
    - iApply (wp_int_ge _ _ _ i 0); [done|done|]. iNext.
      iApply ("HΦ" with "[] [$Hk $HP]"). iPureIntro. rewrite i2v_bool_Some.
      do 2 f_equal. apply bool_decide_ext. lia.
  Qed.

  Lemma wps_axis_advance Q Φ k kv i up nd left s :
    has_layout_loc k (it_layout i32) -> val_to_Z kv i32 = Some i -> nd ∈ i32 ->
    i = axis_position up nd (S left) ->
    k ↦ kv -∗ (∀ v, ⌜val_to_Z v i32 = Some (i + axis_delta up)%Z⌝ -∗
        k ↦ v -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val k <-{IntOp i32} axis_increment up k; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hk Hkv Hnd Hpos) "Hk Hnext".
    have Hinc := step_in_range _ _ _ _ Hnd (val_to_Z_in_range _ _ _ Hkv) Hpos.
    wps_bind. rewrite /axis_increment. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hkv with "Hk"). iIntros "Hk".
    iApply (wp_int_arithop _ _ _ _ i 1 (i + axis_delta up)); [done|done| | |].
    - by destruct up.
    - by destruct up.
    - iIntros (v Hv). iNext. have Hv' := val_to_of_Z _ _ _ _ Hv.
      iPoseProof (forget_int _ _ _ _ Hk Hkv with "Hk") as "Hk".
      iApply (wps_store _ _ _ (IntOp i32) with "Hk"); first exact (val_to_Z_length _ _ _ Hv').
      iIntros (_) "Hk". by iApply ("Hnext" with "[] Hk").
  Qed.

  Definition axis_init (up : bool) e :=
    if up then Val (i2v 0 i32)
    else BinOp SubOp (IntOp i32) (IntOp i32) e (i2v 1 i32).

  Lemma wps_axis_init Q Φ k up n P e s :
    reads_dim P e (Z.of_nat n) -∗ P -∗ k ↦|it_layout i32| -∗
    (∀ kv, ⌜val_to_Z kv i32 = Some (axis_position up (Z.of_nat n) n)⌝ -∗
      ⌜has_layout_loc k (it_layout i32)⌝ -∗ k ↦ kv -∗ P -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val k <-{IntOp i32} axis_init up e; s) {{ Q, Φ }}.
  Proof.
    iIntros "#Hread HP Hk Hnext".
    destruct up; rewrite /axis_init /axis_position.
    - rewrite Z.sub_diag. iApply (wps_store _ _ _ (IntOp i32) with "Hk"); first done.
      iIntros (Hk) "Hk". by iApply ("Hnext" with "[] [] Hk HP").
    - wps_bind. iApply wp_left_operand.
      iApply ("Hread" with "HP"). iIntros (v Hv) "HP".
      iApply (wp_int_arithop _ _ _ _ (Z.of_nat n) 1 (Z.of_nat n - 1)); [done|done|done| |].
      { destruct (val_to_Z_in_range _ _ _ Hv) as [_ Hmax].
        change (Z.of_nat n - 1 ∈ i32). split; [change (-(2^31) <= Z.of_nat n - 1)|]; lia. }
      iIntros (kv Hkv). iNext. have Hk' := val_to_of_Z _ _ _ _ Hkv.
      iApply (wps_store _ _ _ (IntOp i32) with "Hk"); first exact (val_to_Z_length _ _ _ Hk').
      iIntros (Hk) "Hk". by iApply ("Hnext" with "[] [] Hk HP").
  Qed.
End Axis.
