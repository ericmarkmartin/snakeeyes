From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ssize.
From SnakeEyes.CPython Require Import Fields TruthOps TruthDispatch Probe TypeChecks
  TypeCode TypeOps BaseChain.

Local Open Scope string_scope.

Record scan_frame := {
  mro_arg : loc;
  type_arg : loc;
  base_arg : loc;
  index_var : loc;
  result_var : loc;
  length_var : loc;
}.

Definition scan_blocks size chain frame :=
  subst_stmt [("a_mro", val_of_loc (mro_arg frame)); ("a", val_of_loc (type_arg frame));
              ("b", val_of_loc (base_arg frame)); ("i", val_of_loc (index_var frame));
              ("res", val_of_loc (result_var frame)); ("n", val_of_loc (length_var frame))]
    <$> f_code (impl_is_subtype_with_mro size chain).

Record scan_layout frame : Prop := {
  mro_layout : has_layout_loc (mro_arg frame) void*;
  type_layout : has_layout_loc (type_arg frame) void*;
  base_layout : has_layout_loc (base_arg frame) void*;
  index_layout : has_layout_loc (index_var frame) (it_layout ssize_t);
  result_layout : has_layout_loc (result_var frame) (it_layout i32);
  length_layout : has_layout_loc (length_var frame) (it_layout ssize_t);
}.

Ltac scan_jump :=
  iApply wps_goto; [by rewrite /scan_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Scan.
  Context `{!refinedcG Σ}.

  Definition scan_locals frame : iProp Σ :=
    (index_var frame ↦|it_layout ssize_t| ∗ result_var frame ↦|it_layout i32| ∗
      length_var frame ↦|it_layout ssize_t|)%I.

  Lemma wps_scan_result size chain frame v z (Φ : val -> iProp Σ) :
    scan_layout frame -> val_to_Z v i32 = Some z ->
    result_var frame ↦ v -∗ (result_var frame ↦|it_layout i32| -∗ Φ v) -∗
    WPs Goto "#1" {{ scan_blocks size chain frame, Φ }}.
  Proof.
    intros Hlayout Hv. iIntros "Hr HΦ". scan_jump. wps_bind.
    iApply (wp_int_local _ _ _ _ _ (result_layout _ Hlayout) Hv with "Hr").
    iIntros "Hr". iApply wps_return. iApply "HΦ".
    by iApply (forget_int _ _ _ _ (result_layout _ Hlayout) Hv with "Hr").
  Qed.

  Local Lemma wps_scan_done size chain frame iv nv v i n z (Φ : val -> iProp Σ) :
    scan_layout frame -> val_to_Z iv ssize_t = Some i -> val_to_Z nv ssize_t = Some n ->
    val_to_Z v i32 = Some z ->
    index_var frame ↦ iv -∗ length_var frame ↦ nv -∗ result_var frame ↦ v -∗
    (scan_locals frame -∗ Φ v) -∗
    WPs Goto "#5" {{ scan_blocks size chain frame, Φ }}.
  Proof.
    intros Hlayout Hi Hn Hv. iIntros "Hi Hn Hr HΦ". scan_jump.
    iApply (wps_scan_result _ _ _ _ _ _ Hlayout Hv with "Hr"). iIntros "Hr".
    iApply "HΦ". iFrame "Hr".
    iSplitL "Hi"; first by iApply (forget_int _ _ _ _ (index_layout _ Hlayout) Hi with "Hi").
    by iApply (forget_int _ _ _ _ (length_layout _ Hlayout) Hn with "Hn").
  Qed.

  Local Lemma wps_scan_check size chain frame iv nv i n (Φ : val -> iProp Σ) :
    scan_layout frame -> val_to_Z iv ssize_t = Some i -> val_to_Z nv ssize_t = Some n ->
    index_var frame ↦ iv -∗ length_var frame ↦ nv -∗
    (index_var frame ↦ iv -∗ length_var frame ↦ nv -∗
       WPs Goto (if bool_decide (i < n) then "#4" else "#5")
         {{ scan_blocks size chain frame, Φ }}) -∗
    WPs Goto "#3" {{ scan_blocks size chain frame, Φ }}.
  Proof.
    intros Hlayout Hi Hn. iIntros "Hi Hn Hnext". scan_jump. wps_bind.
    wp_bind. iApply (wp_int_local _ _ _ _ _ (index_layout _ Hlayout) Hi with "Hi").
    iIntros "Hi". wp_bind.
    iApply (wp_int_local _ _ _ _ _ (length_layout _ Hlayout) Hn with "Hn").
    iIntros "Hn". iApply (wp_order _ _ _ i n false); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (i < n)); by iApply ("Hnext" with "Hi Hn").
  Qed.

  (* The loop increments only while the index is strictly below the
     representable tuple length, even at PY_SSIZE_T_MAX. *)
  Local Lemma wps_scan_advance size chain frame iv i n (Φ : val -> iProp Σ) :
    scan_layout frame -> val_to_Z iv ssize_t = Some i -> i < n -> n ∈ ssize_t ->
    index_var frame ↦ iv -∗
    (∀ v, ⌜val_to_Z v ssize_t = Some (i + 1)%Z⌝ -∗ index_var frame ↦ v -∗
       WPs Goto "#3" {{ scan_blocks size chain frame, Φ }}) -∗
    WPs Goto "#8" {{ scan_blocks size chain frame, Φ }}.
  Proof.
    intros Hlayout Hi Hlt Hn. iIntros "Hi Hnext".
    scan_jump. scan_jump. scan_jump.
    by iApply (wps_increment _ _ _ _ _ _ _ (index_layout _ Hlayout) Hi Hlt Hn with "Hi Hnext").
  Qed.

  (* The remaining cells start at i, and n - i is their exact length.
     A hit exits immediately. A miss advances one cell and preserves
     the memory for the tail. *)
  Lemma wps_scan_loop size chain frame m base xs iv i nv n R (Φ : val -> iProp Σ) :
    scan_layout frame -> val_to_Z iv ssize_t = Some i -> val_to_Z nv ssize_t = Some n ->
    n = (i + Z.of_nat (length xs))%Z ->
    valid_pointer R base -∗ live_types R xs -∗ R -∗ tuple_entries m i xs -∗
    mro_arg frame ↦ val_of_loc m -∗ base_arg frame ↦ val_of_loc base -∗
    index_var frame ↦ iv -∗ length_var frame ↦ nv -∗ result_var frame ↦ i2v 0 i32 -∗
    (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z (contains_type base xs))⌝ -∗
       R -∗ tuple_entries m i xs -∗ mro_arg frame ↦ val_of_loc m -∗
       base_arg frame ↦ val_of_loc base -∗ scan_locals frame -∗ Φ v) -∗
    WPs Goto "#3" {{ scan_blocks size chain frame, Φ }}.
  Proof.
    revert iv i. induction xs as [|x xs IH].
    all: intros iv i Hlayout Hi Hn Hlen;
      iIntros "#Hbase #Hlive HR Hcells Hm Hb Hi Hn Hr HΦ";
      iApply (wps_scan_check _ _ _ _ _ _ _ _ Hlayout Hi Hn with "Hi Hn");
      iIntros "Hi Hn".
    - rewrite bool_decide_false; last by simpl in Hlen; lia.
      iApply (wps_scan_done _ _ _ _ _ _ _ _ 0 _ Hlayout Hi Hn with "Hi Hn Hr"); first done.
      iIntros "Hlocals". by iApply ("HΦ" with "[] HR Hcells Hm Hb Hlocals").
    - have Hlt : i < n by rewrite length_cons Nat2Z.inj_succ in Hlen; lia.
      rewrite bool_decide_true; last done. scan_jump. wps_bind.
      iDestruct "Hlive" as "[#Hx #Hxs]". iDestruct "Hcells" as "[Hcell Htail]".
      iPoseProof (read_tuple_item _ _ m iv i x (mro_layout _ Hlayout)
        (index_layout _ Hlayout) Hi) as "#Hitem".
      iPoseProof (read_local _ base (base_layout _ Hlayout)) as "#Harg".
      iPoseProof (read_cast with "Harg") as "#Hcast".
      iPoseProof (read_type_equal with "Hx Hbase Hitem Hcast") as "#Htest".
      iApply ("Htest" with "[$Hm $Hi $Hcell $Hb $HR]").
      iIntros (v Hv) "((Hm & Hi & Hcell) & Hb & HR)".
      iApply (wps_if _ _ _ _ _ _ _ _ Hv).
      destruct (same_type x base) eqn:Hx.
      + scan_jump.
        iPoseProof (forget_int _ _ _ 0 (result_layout _ Hlayout) with "Hr") as "Hr"; first done.
        iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first done.
        iIntros (_) "Hr".
        iApply (wps_scan_done _ _ _ _ _ _ _ _ 1 _ Hlayout Hi Hn with "Hi Hn Hr"); first done.
        iIntros "Hlocals". iApply ("HΦ" with "[] HR [$Hcell $Htail] Hm Hb Hlocals").
        done.
      + iApply (wps_scan_advance _ _ _ _ _ _ _ Hlayout Hi Hlt
          (val_to_Z_in_range _ _ _ Hn) with "Hi").
        iIntros (next Hstep) "Hi".
        iApply (IH next (i + 1)%Z Hlayout Hstep Hn with "Hbase Hxs HR Htail Hm Hb Hi Hn Hr").
        { rewrite length_cons Nat2Z.inj_succ in Hlen. lia. }
        iIntros (r Hr) "HR Htail Hm Hb Hlocals".
        iApply ("HΦ" with "[] HR [$Hcell $Htail] Hm Hb Hlocals"). done.
  Qed.
End Scan.
