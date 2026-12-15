From Stdlib Require Import List Lia.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Stack Unary.
From SnakeEyes.CPython Require Import TruthOps Probe Payload FeatureSizes IndexedCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition in_range i n := bool_decide (0 <= i < n).

Lemma at_index_none {O} (items : list O) i :
  at_index items i = None <-> in_range i (Z.of_nat (length items)) = false.
Proof.
  rewrite /at_index /in_range bool_decide_eq_false.
  destruct (i <? 0)%Z eqn:Hi.
  - apply Z.ltb_lt in Hi. split; [lia|done].
  - apply Z.ltb_ge in Hi. rewrite nth_error_None. lia.
Qed.

(* C converts a negative Py_ssize_t to size_t modulo 2^64. The resulting
   comparison is a bounds test for every signed index, including the
   most negative one. *)
Definition as_size_t x := x mod (max_int u64 + 1).

Lemma unsigned_valid_index i n :
  i ∈ ssize_t -> n ∈ ssize_t -> 0 <= n ->
  (as_size_t i < as_size_t n <-> 0 <= i < n).
Proof.
  intros [Hi Hmax] [_ Hn] Hnonneg.
  change (-9223372036854775808 <= i) in Hi.
  change (i <= 9223372036854775807) in Hmax.
  change (n <= 9223372036854775807) in Hn.
  rewrite /as_size_t.
  change ((i mod 18446744073709551616 < n mod 18446744073709551616) <-> 0 <= i < n).
  rewrite (Z.mod_small n); last lia.
  destruct (decide (0 <= i)).
  - rewrite Z.mod_small; lia.
  - have Hmod : i mod 18446744073709551616 = i + 18446744073709551616.
    { symmetry. apply Z.mod_unique with (-1); lia. }
    rewrite Hmod. lia.
Qed.

(* The pinned Caesium rule requires the integer itself to fit the target
   type. Thus the C arithmetic lemma above cannot give a WP for this cast. *)
Lemma negative_cast_unavailable σ v i result :
  val_to_Z v ssize_t = Some i -> i < 0 ->
  ~ eval_un_op (CastOp (IntOp u64)) (IntOp ssize_t) σ v result.
Proof.
  intros Hv Hi. inversion 1; simplify_eq.
  revert select (val_of_Z _ _ _ = _).
  intros Hcast. apply val_of_Z_in_range in Hcast.
  destruct Hcast as [Hlow _]. change (0 <= i) in Hlow. lia.
Qed.

Lemma nonnegative_size_t v i :
  val_to_Z v ssize_t = Some i -> 0 <= i -> i ∈ u64.
Proof.
  intros Hv Hi. destruct (val_to_Z_in_range _ _ _ Hv) as [_ Hmax].
  change (i <= 9223372036854775807) in Hmax.
  split; first done. change (i <= 18446744073709551615). lia.
Qed.

Section ValidIndex.
  Context `{!refinedcG Σ}.

  Definition valid_index_at (api : loc) (i : Z) : iProp Σ :=
    (□ ∀ iv nv n, ⌜val_to_Z iv ssize_t = Some i⌝ -∗
       ⌜val_to_Z nv ssize_t = Some n⌝ -∗ ⌜0 <= n⌝ -∗
       reads_flag emp (Call (Val api) [Val iv; Val nv]) (in_range i n))%I.

  Lemma wp_valid_index_nonnegative api i :
    0 <= i -> fntbl_entry api impl_valid_index -∗ valid_index_at api i.
  Proof.
    intros Hi0. iIntros "#Hfn !>" (iv nv n Hi Hn Hn0). iIntros "!>" (Φ) "_ HΦ".
    iApply (wp_call (val_of_loc api) [iv; nv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first exact (val_to_Z_length _ _ _ Hi).
      constructor; [exact (val_to_Z_length _ _ _ Hn)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|it_layout ssize_t| ∗ b ↦|it_layout ssize_t| ∗ Φ v)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hb & HΦ)". by iFrame. }
      iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. wp_bind.
      iApply (wp_int_local _ _ _ _ _ Ha Hi with "Ha"). iIntros "Ha". wp_bind.
      iApply (wp_integer_cast _ _ i); [done|by eapply nonnegative_size_t|].
      iIntros (r Hr). wp_bind.
      iApply (wp_int_local _ _ _ _ _ Hb Hn with "Hb"). iIntros "Hb". wp_bind.
      iApply (wp_integer_cast _ _ n); [done|by eapply nonnegative_size_t|].
      iIntros (s Hs). iApply (wp_order _ _ u64 i n false); [done|done|]. iNext.
      iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_int _ _ _ _ Ha Hi with "Ha").
      iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hn with "Hb").
      iApply ("HΦ" with "[] []"); last done. iPureIntro.
      rewrite i2v_bool_Some /in_range. do 2 f_equal. apply bool_decide_ext. lia.
  Qed.
End ValidIndex.

Definition negative_index (b : loc) :=
  BinOp (LtOp i32) (IntOp ssize_t) (IntOp ssize_t)
    (use{IntOp ssize_t} (Val b))%E (UnOp (CastOp (IntOp ssize_t)) (IntOp i32) (i2v 0 i32)).

Definition past_end (b : loc) size a :=
  BinOp (GeOp i32) (IntOp ssize_t) (IntOp ssize_t)
    (use{IntOp ssize_t} (Val b))%E (size_call_expr size a).

Definition out_of_bounds kind (valid size a b : loc) :=
  match kind with
  | TuplePayload => LogicalOr (IntOp i32) (IntOp i32) i32 (negative_index b) (past_end b size a)
  | ListPayload => negative_test (Call (Val valid)
      [(use{IntOp ssize_t} (Val b))%E; size_call_expr size a])
  end.

Section Bounds.
  Context `{!refinedcG Σ}.

  Lemma wp_int_ge (v u : val) it n m (Φ : val -> iProp Σ) :
    val_to_Z v it = Some n -> val_to_Z u it = Some m ->
    ▷ Φ (i2v (bool_to_Z (bool_decide (n >= m))) i32) -∗
    WP BinOp (GeOp i32) (IntOp it) (IntOp it) (Val v) (Val u) {{ Φ }}.
  Proof.
    iIntros (Hv Hu) "H".
    iApply (wp_binop_det_pure (i2v (bool_to_Z (bool_decide (n >= m))) i32)); last done.
    intros σ result. split.
    - inversion 1; simplify_eq/=.
      all: try match goal with H : val_of_Z _ _ None = Some _ |- _ =>
        rewrite val_of_Z_bool in H; congruence end.
    - intros ->. eapply RelOpII; [|exact Hv|exact Hu|apply val_of_Z_bool]. done.
  Qed.

  Lemma read_negative_index b iv i :
    has_layout_loc b (it_layout ssize_t) -> val_to_Z iv ssize_t = Some i ->
    ⊢ reads_flag (b ↦ iv) (negative_index b) (bool_decide (i < 0)).
  Proof.
    intros Hb Hi. iIntros "!>" (Φ) "Hb HΦ". rewrite /negative_index. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb". wp_bind.
    iApply (wp_cast_int _ _ (i2v 0 ssize_t) 0); [done|done|]. iNext.
    iApply (wp_order _ _ _ i 0 false); [done|done|]. iNext.
    iApply ("HΦ" with "[] Hb"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_past_end_with (S : iProp Σ) b iv i size a p n :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i ->
    reads_size S (call_ptr size p) n -∗
    reads_flag (b ↦ iv ∗ a ↦ val_of_loc p ∗ S)
      (past_end b size a) (bool_decide (i >= n)).
  Proof.
    intros Ha Hb Hi. iIntros "#Hsize !>" (Φ) "(Hb & Ha & Hlen) HΦ".
    iPoseProof (read_size_call a p _ _ _ Ha with "Hsize") as "#Hcall".
    rewrite /past_end. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb". wp_bind.
    iApply ("Hcall" with "[$Ha $Hlen]"). iIntros (nv Hn) "[Ha Hlen]".
    iApply (wp_int_ge _ _ _ i n); [done|done|]. iNext.
    iApply ("HΦ" with "[] [$Hb $Ha $Hlen]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_past_end b iv i size a p n :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i ->
    fntbl_entry size impl_Py_SIZE -∗
    reads_flag (b ↦ iv ∗ a ↦ val_of_loc p ∗ var_size p n)
      (past_end b size a) (bool_decide (i >= n)).
  Proof.
    iIntros (Ha Hb Hi) "Hsize".
    iApply (read_past_end_with _ _ _ _ _ _ _ _ Ha Hb Hi with "[Hsize]").
    by iApply (read_Py_SIZE with "Hsize").
  Qed.

  (* The list ABI only depends on this internal helper. A nonnegative
     index can link to the actual translated helper via the lemma above. *)
  Definition index_guard kind valid i : iProp Σ :=
    match kind with ListPayload => valid_index_at valid i | TuplePayload => True end%I.

  Lemma read_bounds_with (S : iProp Σ) kind valid size a b p iv i n :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i -> 0 <= n ->
    reads_size S (call_ptr size p) n -∗ index_guard kind valid i -∗
    reads_flag (b ↦ iv ∗ a ↦ val_of_loc p ∗ S)
      (out_of_bounds kind valid size a b) (negb (in_range i n)).
  Proof.
    intros Ha Hb Hi Hn. iIntros "#Hsize Hguard". destruct kind.
    - iApply flag_negate. iDestruct "Hguard" as "#Hguard".
      iIntros "!>" (Φ) "(Hb & Ha & Hlen) HΦ".
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
      iPoseProof (read_size_call a p _ _ _ Ha with "Hsize") as "#Hcall".
      iApply ("Hcall" with "[$Ha $Hlen]"). iIntros (nv Hnv) "[Ha Hlen]".
      iPoseProof ("Hguard" $! iv nv n with "[] [] []") as "#Hvalid"; try done.
      iApply ("Hvalid" with "[]"); first done. iIntros (v Hv) "_".
      by iApply ("HΦ" with "[] [$Hb $Ha $Hlen]").
    - replace (negb (in_range i n)) with (bool_decide (i < 0) || bool_decide (i >= n))%bool
        by (rewrite /in_range; repeat case_bool_decide; simpl; try done; lia).
      iApply (flag_or with "[] []").
      + iPoseProof (read_negative_index _ _ _ Hb Hi) as "#Hnegative".
        iApply (flag_access with "[] Hnegative"). iIntros "!> [$ H]". iIntros "Hb". iFrame.
      + by iApply (read_past_end_with _ _ _ _ _ _ _ _ Ha Hb Hi with "Hsize").
  Qed.

  Lemma read_bounds kind valid size a b p iv i n :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i -> 0 <= n ->
    fntbl_entry size impl_Py_SIZE -∗ index_guard kind valid i -∗
    reads_flag (b ↦ iv ∗ a ↦ val_of_loc p ∗ var_size p n)
      (out_of_bounds kind valid size a b) (negb (in_range i n)).
  Proof.
    iIntros (Ha Hb Hi Hn) "Hsize Hguard".
    iApply (read_bounds_with _ _ _ _ _ _ _ _ _ _ Ha Hb Hi Hn with "[Hsize] Hguard").
    by iApply (read_Py_SIZE with "Hsize").
  Qed.
End Bounds.
