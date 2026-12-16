From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch Memory.
From SnakeEyes.CPython Require Import MemCopyModel GenericZero.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* A Caesium model of the libc loop. The cast must be defined in
   Caesium. In particular this covers the zero used in CPython. *)
Definition memset_body : function := {|
  f_args := [("dest", void*); ("value", it_layout i32); ("n", it_layout u64)];
  f_local_vars := [("i", it_layout u64)];
  f_init := "init";
  f_code := (
    <[ "init" := "i" <-{IntOp u64} (i2v 0 u64); Goto "check" ]> $
    <[ "check" :=
      if{IntOp i32, None}: (use{IntOp u64} "i") <{IntOp u64,IntOp u64,i32} (use{IntOp u64} "n")
      then Goto "fill" else Goto "done" ]> $
    <[ "fill" :=
      byte_at "dest" "i" <-{IntOp u8} UnOp (CastOp (IntOp u8)) (IntOp i32) (use{IntOp i32} "value");
      "i" <-{IntOp u64} (use{IntOp u64} "i") +{IntOp u64,IntOp u64} (i2v 1 u64);
      Goto "check" ]> $
    <[ "done" := Return (use{PtrOp} "dest") ]> $∅)%E
|}.

Definition memset_blocks (a b l k : loc) :=
  subst_stmt [("dest", val_of_loc a); ("value", val_of_loc b);
    ("n", val_of_loc l); ("i", val_of_loc k)] <$> f_code memset_body.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma wps_fill_check a b l k nv n iv i Φ :
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    val_to_Z nv u64 = Some n -> val_to_Z iv u64 = Some i ->
    l ↦ nv -∗ k ↦ iv -∗
    (l ↦ nv -∗ k ↦ iv -∗ WPs (if bool_decide (i < n) then Goto "fill" else Goto "done")
      {{ memset_blocks a b l k, Φ }}) -∗
    WPs Goto "check" {{ memset_blocks a b l k, Φ }}.
  Proof.
    iIntros (Hl Hk Hn Hi) "Hl Hk Hnext". copy_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hi with "Hk"). iIntros "Hk".
    iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hl Hn with "Hl"). iIntros "Hl".
    iApply (wp_int_lt _ _ _ i n); [done|done|]. iNext.
    destruct (bool_decide (i < n)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Hl Hk").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Hl Hk").
  Qed.

  Lemma wps_fill_byte a b k dst cv c iv i byte old s blocks Φ :
    has_layout_loc a void* -> has_layout_loc b (it_layout i32) ->
    has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i ->
    val_to_Z cv i32 = Some c -> val_of_Z c u8 (val_to_byte_prov cv) = Some [byte] ->
    a ↦ val_of_loc dst -∗ b ↦ cv -∗ k ↦ iv -∗ byte_address dst i ↦ [old] -∗
    (a ↦ val_of_loc dst -∗ b ↦ cv -∗ k ↦ iv -∗
      byte_address dst i ↦ [byte] -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (byte_at (Val a) (Val k) <-{IntOp u8}
      UnOp (CastOp (IntOp u8)) (IntOp i32) (use{IntOp i32} (Val b)); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb Hk Hi Hc Hbyte) "Ha Hb Hk Hold Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hold") as "#Hd".
    wps_bind. iApply wp_operand. iApply (wp_int_local _ _ _ _ _ Hb Hc with "Hb"). iIntros "Hb".
    iApply (wp_cast_int _ _ _ _ _ _ _ Hc Hbyte). iNext. wps_bind.
    iApply (wp_byte_at _ _ _ _ _ _ Ha Hk Hi with "Hd Ha Hk"). iIntros "Ha Hk".
    iAssert (byte_address dst i ↦|it_layout u8|)%I with "[Hold]" as "Hdst".
    { iExists [old]. iFrame. iSplit; first done. iPureIntro. by apply has_layout_loc_1. }
    iApply (wps_store _ _ _ (IntOp u8) with "Hdst"); first done.
    iIntros (_) "Hdst". by iApply ("Hnext" with "Ha Hb Hk Hdst").
  Qed.

  Lemma wps_fill_loop a b l k dst cv c byte nv n old iv i (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b (it_layout i32) ->
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    val_to_Z cv i32 = Some c -> val_of_Z c u8 (val_to_byte_prov cv) = Some [byte] ->
    val_to_Z nv u64 = Some n -> val_to_Z iv u64 = Some i ->
    i + Z.of_nat (length old) = n ->
    a ↦ val_of_loc dst -∗ b ↦ cv -∗ l ↦ nv -∗ k ↦ iv -∗ byte_address dst i ↦ old -∗
    (a ↦ val_of_loc dst -∗ b ↦ cv -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
      byte_address dst i ↦ replicate (length old) byte -∗ Φ (val_of_loc dst)) -∗
    WPs Goto "check" {{ memset_blocks a b l k, Φ }}.
  Proof.
    intros Ha Hb Hl Hk Hc Hbyte Hn. revert iv i.
    induction old as [|first old IH]; intros iv i Hi Htotal;
      iIntros "Ha Hb Hl Hk Hd Hnext";
      iApply (wps_fill_check _ _ _ _ _ _ _ _ _ Hl Hk Hn Hi with "Hl Hk"); iIntros "Hl Hk".
    - simpl in Htotal. rewrite bool_decide_false; last lia. copy_jump.
      wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
      by iApply ("Hnext" with "Ha Hb Hl Hk Hd").
    - simpl in Htotal. rewrite bool_decide_true; last lia. copy_jump.
      iEval (rewrite heap_mapsto_cons) in "Hd". iDestruct "Hd" as "[Hd Hdtail]".
      iApply (wps_fill_byte _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hk Hi Hc Hbyte with "Ha Hb Hk Hd").
      iIntros "Ha Hb Hk Hd".
      have Hinc : i + 1 ∈ u64.
      { have [Hi' _] := val_to_Z_in_range _ _ _ Hi.
        have [_ Hn'] := val_to_Z_in_range _ _ _ Hn. split; lia. }
      iApply (wps_copy_increment _ _ _ _ _ _ Hk Hi Hinc with "Hk"). iIntros (u Hu) "Hk".
      iEval (rewrite -byte_address_step) in "Hdtail".
      iApply (IH u (i + 1) Hu ltac:(lia) with "Ha Hb Hl Hk Hdtail").
      iIntros "Ha Hb Hl Hk Hdtail". iApply ("Hnext" with "Ha Hb Hl Hk [Hd Hdtail]").
      rewrite /= (heap_mapsto_cons _ _ (replicate (length old) byte)) -byte_address_step. by iFrame.
  Qed.
End Loop.

Section Model.
  Context `{!refinedcG Σ}.

  Theorem wp_memset_bytes api dst cv c byte nv old :
    val_to_Z cv i32 = Some c -> val_of_Z c u8 (val_to_byte_prov cv) = Some [byte] ->
    val_to_Z nv u64 = Some (Z.of_nat (length old)) ->
    fntbl_entry api memset_body -∗ dst ↦ old -∗
    WP Call (Val api) [Val dst; Val cv; Val nv] {{ r,
      ⌜r = val_of_loc dst⌝ ∗ dst ↦ replicate (length old) byte }}.
  Proof.
    iIntros (Hc Hbyte Hn) "Hentry Hd".
    iApply (wp_call (val_of_loc api) [val_of_loc dst; cv; nv] with "Hentry").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hc).
      constructor; [exact (val_to_Z_length _ _ _ Hn)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|l ? lastarg ? Hl Hend]; subst. inversion Hend; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hsize.
      destruct locals as [|k [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hl & _)". iDestruct "Hlocals" as "[Hk _]".
      iExists (λ r, (a ↦|void*| ∗ b ↦|it_layout i32| ∗ l ↦|it_layout u64| ∗ k ↦|it_layout u64| ∗
        ⌜r = val_of_loc dst⌝ ∗ dst ↦ replicate (length old) byte)%I).
      iSplitL; last first.
      { iIntros (r) "(Ha & Hb & Hl & Hk & Hpost)". simpl. by iFrame. }
      copy_jump. iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first done.
      iIntros (Hk) "Hk".
      iApply (wps_fill_loop a b l k dst cv c byte nv _ old (i2v 0 u64) 0 _
        Ha Hb Hl Hk Hc Hbyte Hn ltac:(done) ltac:(lia) with "Ha Hb Hl Hk [Hd]").
      + by rewrite /byte_address offset_loc_0.
      + iIntros "Ha Hb Hl Hk Hd". rewrite /byte_address offset_loc_0.
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hb Hc with "Hb") as "Hb".
        iPoseProof (forget_int _ _ _ _ Hl Hn with "Hl") as "Hl". by iFrame.
  Qed.

  Corollary wp_zero_block api : fntbl_entry api memset_body -∗ zero_block api.
  Proof.
    iIntros "#Hfn !>" (p v data Hv) "Hp".
    iPoseProof (wp_memset_bytes api p (i2v 0 i32) 0 zero_byte _ _
      ltac:(done) ltac:(cbv; do 3 f_equal; by apply byte_eq) Hv with "Hfn Hp") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (r) "[_ $]".
  Qed.
End Model.
