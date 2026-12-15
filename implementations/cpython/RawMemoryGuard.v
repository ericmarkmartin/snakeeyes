From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Probe RawMemoryBlock.

Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition zero_arg (a : loc) :=
  BinOp (EqOp i32) (IntOp u64) (IntOp u64) (use{IntOp u64} (Val a))%E
    (UnOp (CastOp (IntOp u64)) (IntOp i32) (Val (i2v 0 i32))).
Definition set_one (a : loc) s :=
  (Val a <-{IntOp u64} UnOp (CastOp (IntOp u64)) (IntOp i32) (Val (i2v 1 i32)); s)%E.
Definition raw_guard e := (if{IntOp i32, Some "#1"}: e then Goto "#2" else Goto "#3")%E.

Section Guard.
  Context `{!refinedcG Σ}.

  Lemma read_zero_arg a v n :
    has_layout_loc a (it_layout u64) -> val_to_Z v u64 = Some n ->
    ⊢ reads_flag (a ↦ v) (zero_arg a) (bool_decide (n = 0)).
  Proof.
    intros Ha Hv. iIntros "!>" (Φ) "Ha Hnext". rewrite /zero_arg. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    iApply ("Hnext" with "[] Ha"). by rewrite i2v_bool_Some.
  Qed.

  Lemma wps_set_one Q Φ a v n s :
    has_layout_loc a (it_layout u64) -> val_to_Z v u64 = Some n ->
    a ↦ v -∗ (a ↦ i2v 1 u64 -∗ WPs s {{ Q, Φ }}) -∗ WPs (set_one a s) {{ Q, Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha Hnext". rewrite /set_one. wps_bind.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha".
    iApply (wps_store _ _ _ (IntOp u64) with "Ha"); first done.
    iIntros (_) "Ha". by iApply "Hnext".
  Qed.

  (* Both malloc and realloc have this prefix. Only the final call
     differs. The next block gets the precise u64 argument value. *)
  Lemma wps_raw_extent Q Φ a v n :
    Q !! "#0" = Some (raw_guard (zero_arg a)) ->
    Q !! "#2" = Some (set_one a (Goto "#1")) ->
    Q !! "#3" = Some (Goto "#1") ->
    has_layout_loc a (it_layout u64) -> val_to_Z v u64 = Some n ->
    a ↦ v -∗
    (∀ u, ⌜val_to_Z u u64 = Some (raw_extent n)⌝ -∗ a ↦ u -∗ WPs Goto "#1" {{ Q, Φ }}) -∗
    WPs Goto "#0" {{ Q, Φ }}.
  Proof.
    iIntros (H0 H2 H3 Ha Hv) "Ha Hnext".
    iApply (wps_goto _ _ _ _ H0). iNext. rewrite /raw_guard. wps_bind.
    iPoseProof (read_zero_arg _ _ _ Ha Hv) as "#Htest".
    iApply ("Htest" with "Ha"). iIntros (r Hr) "Ha".
    iApply (wps_if _ _ _ _ _ _ _ _ Hr). rewrite /raw_extent.
    destruct (decide (n = 0)) as [->|Hnz].
    - iApply (wps_goto _ _ _ _ H2). iNext.
      iApply (wps_set_one _ _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      by iApply ("Hnext" with "[] Ha").
    - rewrite (bool_decide_false (n = 0)); last done.
      iApply (wps_goto _ _ _ _ H3). iNext. by iApply ("Hnext" with "[] Ha").
  Qed.

  Lemma wps_raw_factors Q Φ a b u v n k :
    Q !! "#0" = Some (raw_guard
       (LogicalOr (IntOp i32) (IntOp i32) i32 (zero_arg a) (zero_arg b))) ->
    Q !! "#2" = Some (set_one a (set_one b (Goto "#1"))) ->
    Q !! "#3" = Some (Goto "#1") ->
    has_layout_loc a (it_layout u64) -> has_layout_loc b (it_layout u64) ->
    val_to_Z u u64 = Some n -> val_to_Z v u64 = Some k ->
    a ↦ u -∗ b ↦ v -∗
    (∀ x y, ⌜val_to_Z x u64 = Some (raw_factor n k)⌝ -∗
      ⌜val_to_Z y u64 = Some (raw_factor k n)⌝ -∗
      a ↦ x -∗ b ↦ y -∗ WPs Goto "#1" {{ Q, Φ }}) -∗
    WPs Goto "#0" {{ Q, Φ }}.
  Proof.
    iIntros (H0 H2 H3 Ha Hb Hu Hv) "Ha Hb Hnext".
    iApply (wps_goto _ _ _ _ H0). iNext. rewrite /raw_guard. wps_bind.
    iPoseProof (read_zero_arg _ _ _ Ha Hu) as "#Hfirst".
    iPoseProof (read_zero_arg _ _ _ Hb Hv) as "#Hsecond".
    iPoseProof (flag_access (a ↦ u ∗ b ↦ v)%I with "[] Hfirst") as "#Hleft".
    { iIntros "!> [$ Hb] $". done. }
    iPoseProof (flag_access (a ↦ u ∗ b ↦ v)%I with "[] Hsecond") as "#Hright".
    { iIntros "!> [Ha $] $". done. }
    iPoseProof (flag_or with "Hleft Hright") as "#Htest".
    iApply ("Htest" with "[$Ha $Hb]"). iIntros (r Hr) "[Ha Hb]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hr). rewrite /raw_factor (Z.mul_comm k n).
    have -> : (bool_decide (n = 0) || bool_decide (k = 0)) = bool_decide (n * k = 0).
    { rewrite -bool_decide_or. apply bool_decide_ext. by rewrite Z.mul_eq_0. }
    destruct (decide (n * k = 0)) as [Hz|Hnz].
    - rewrite (bool_decide_true (n * k = 0)); last done.
      iApply (wps_goto _ _ _ _ H2). iNext.
      iApply (wps_set_one _ _ _ _ _ _ Ha Hu with "Ha"). iIntros "Ha".
      iApply (wps_set_one _ _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      by iApply ("Hnext" with "[] [] Ha Hb").
    - rewrite (bool_decide_false (n * k = 0)); last done.
      iApply (wps_goto _ _ _ _ H3). iNext. by iApply ("Hnext" with "[] [] Ha Hb").
  Qed.
End Guard.
