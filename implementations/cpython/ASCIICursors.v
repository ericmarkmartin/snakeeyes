From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ASCIIPrefix ASCIIMemory TruthDispatch TruthOps.

Local Open Scope Z_scope.

Definition scan_add (a : loc) (k : Z) :=
  ((use{PtrOp} (Val a)) at_offset{it_layout u8, PtrOp, IntOp i32} (i2v k i32))%E.

Definition scan_count (a base : loc) it :=
  UnOp (CastOp (IntOp it)) (IntOp ptrdiff_t)
    ((use{PtrOp} (Val a)) sub_ptr{it_layout u8, PtrOp, PtrOp} (use{PtrOp} (Val base)))%E.

Section Cursors.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wp_scan_add a p k Φ :
    has_layout_loc a void* -> val_to_Z (i2v k i32) i32 = Some k ->
    a ↦ val_of_loc p -∗ loc_in_bounds (p +ₗ k) 0 -∗
    (a ↦ val_of_loc p -∗ Φ (val_of_loc (p +ₗ k))) -∗
    WP scan_add a k {{ Φ }}.
  Proof.
    iIntros (Ha Hk) "Ha #Hb Hnext". rewrite /scan_add. iApply wp_right_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ p _ _ k); [apply val_to_of_loc|done|by rewrite offset_loc_sz1|].
    iNext. rewrite offset_loc_sz1; last done. by iApply "Hnext".
  Qed.

  Lemma wps_advance a p k s Q Φ :
    has_layout_loc a void* -> val_to_Z (i2v k i32) i32 = Some k ->
    a ↦ val_of_loc p -∗ loc_in_bounds (p +ₗ k) 0 -∗
    (a ↦ val_of_loc (p +ₗ k) -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val a <-{PtrOp} (scan_add a k); s) {{ Q, Φ }}.
  Proof.
    iIntros (Ha Hk) "Ha #Hb Hnext". wps_bind.
    iApply (wp_scan_add _ _ _ _ Ha Hk with "Ha Hb"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (_) "Ha". by iApply "Hnext".
  Qed.

  Lemma wp_scan_compare_at q R a z p bs (eq : bool) Φ :
    has_layout_loc a void* -> has_layout_loc z void* ->
    a ↦ val_of_loc p -∗ z ↦ val_of_loc (p +ₗ scan_size bs) -∗
    scan_view_at q R p bs -∗ R -∗
    (a ↦ val_of_loc p -∗ z ↦ val_of_loc (p +ₗ scan_size bs) -∗ R -∗
      Φ (i2v (bool_to_Z (if eq then bool_decide (scan_size bs = 0)
                         else bool_decide (0 < scan_size bs))) i32)) -∗
    WP BinOp (if eq then EqOp i32 else LtOp i32) PtrOp PtrOp
      (use{PtrOp} (Val a))%E (use{PtrOp} (Val z))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hz) "Ha Hz #Hview HR Hnext".
    iDestruct (scan_end_bounds_at with "Hview HR") as "#Hend".
    iDestruct "Hview" as "[#Hvalid _]".
    iAssert (loc_in_bounds p 0) as "#Hb"; first by iDestruct ("Hvalid" with "HR") as "[$ _]".
    iApply wp_left_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Hz with "Hz"). iIntros "Hz".
    iApply (wp_ptr_relop _ _ _ _ _ _ _
      (if eq then bool_decide (scan_size bs = 0) else bool_decide (0 < scan_size bs))
      i32 with "Hb Hend"); [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool| |].
    - destruct eq; simpl; last rewrite bool_decide_true //.
      all: do 2 f_equal; apply bool_decide_ext; unfold addr; lia.
    - iSplit; first by iDestruct ("Hvalid" with "HR") as "[_ $]".
      iSplit.
      + iDestruct ("Hvalid" with "HR") as "[_ Halive]".
        by iApply (alloc_alive_loc_mono with "Halive").
      + iNext. by iApply ("Hnext" with "Ha Hz HR").
  Qed.

  Lemma wp_scan_compare R a z p bs (eq : bool) Φ :
    has_layout_loc a void* -> has_layout_loc z void* ->
    a ↦ val_of_loc p -∗ z ↦ val_of_loc (p +ₗ scan_size bs) -∗
    scan_view R p bs -∗ R -∗
    (a ↦ val_of_loc p -∗ z ↦ val_of_loc (p +ₗ scan_size bs) -∗ R -∗
      Φ (i2v (bool_to_Z (if eq then bool_decide (scan_size bs = 0)
                         else bool_decide (0 < scan_size bs))) i32)) -∗
    WP BinOp (if eq then EqOp i32 else LtOp i32) PtrOp PtrOp
      (use{PtrOp} (Val a))%E (use{PtrOp} (Val z))%E {{ Φ }}.
  Proof. exact (wp_scan_compare_at 1%Qp R a z p bs eq Φ). Qed.

  Lemma wp_scan_word_guard_at q R a z p bs Φ :
    has_layout_loc a void* -> has_layout_loc z void* -> word_aligned p ->
    a ↦ val_of_loc p -∗ z ↦ val_of_loc (p +ₗ scan_size bs) -∗
    scan_view_at q R p bs -∗ scan_guards p bs -∗ R -∗
    (a ↦ val_of_loc p -∗ z ↦ val_of_loc (p +ₗ scan_size bs) -∗ R -∗
      Φ (i2v (bool_to_Z (bool_decide (8 ≤ scan_size bs))) i32)) -∗
    WP BinOp (LeOp i32) PtrOp PtrOp (scan_add a 8) (use{PtrOp} (Val z))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hz Hp) "Ha Hz #Hview #Hguard HR Hnext".
    iDestruct (scan_guard_here _ _ Hp with "Hguard") as "#Hb".
    iDestruct (scan_end_bounds_at with "Hview HR") as "#Hend".
    iDestruct "Hview" as "[#Hvalid _]".
    iApply wp_left_operand. iApply (wp_scan_add _ _ 8 _ Ha with "Ha Hb"); first done.
    iIntros "Ha". iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Hz with "Hz"). iIntros "Hz".
    iApply (wp_ptr_relop _ _ _ _ _ _ _ (bool_decide (8 ≤ scan_size bs)) i32
      with "Hb Hend"); [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool| |].
    - simpl. rewrite bool_decide_true; last done.
      do 2 f_equal. apply bool_decide_ext. unfold addr. lia.
    - iSplit.
      + iDestruct ("Hvalid" with "HR") as "[_ Halive]".
        by iApply (alloc_alive_loc_mono with "Halive").
      + iSplit.
        * iDestruct ("Hvalid" with "HR") as "[_ Halive]".
          by iApply (alloc_alive_loc_mono with "Halive").
        * iNext. by iApply ("Hnext" with "Ha Hz HR").
  Qed.

  Lemma wp_scan_word_guard R a z p bs Φ :
    has_layout_loc a void* -> has_layout_loc z void* -> word_aligned p ->
    a ↦ val_of_loc p -∗ z ↦ val_of_loc (p +ₗ scan_size bs) -∗
    scan_view R p bs -∗ scan_guards p bs -∗ R -∗
    (a ↦ val_of_loc p -∗ z ↦ val_of_loc (p +ₗ scan_size bs) -∗ R -∗
      Φ (i2v (bool_to_Z (bool_decide (8 ≤ scan_size bs))) i32)) -∗
    WP BinOp (LeOp i32) PtrOp PtrOp (scan_add a 8) (use{PtrOp} (Val z))%E {{ Φ }}.
  Proof. exact (wp_scan_word_guard_at 1%Qp R a z p bs Φ). Qed.

  Lemma wp_scan_count R a base p bs it Φ :
    has_layout_loc a void* -> has_layout_loc base void* ->
    scanned bs ∈ ptrdiff_t -> scanned bs ∈ it ->
    a ↦ val_of_loc (p +ₗ scanned bs) -∗ base ↦ val_of_loc p -∗
    scan_view R p bs -∗ R -∗
    (∀ v, ⌜val_to_Z v it = Some (scanned bs)⌝ -∗
      a ↦ val_of_loc (p +ₗ scanned bs) -∗ base ↦ val_of_loc p -∗ R -∗ Φ v) -∗
    WP scan_count a base it {{ Φ }}.
  Proof.
    iIntros (Ha Hbase Hrange Hit) "Ha Hbase #Hview HR Hnext".
    iDestruct (scan_view_bounds with "Hview HR") as "#Hsrc".
    iDestruct (loc_in_bounds_shorten _ _ 0 with "Hsrc") as "#Hb"; first lia.
    iAssert (loc_in_bounds (p +ₗ scanned bs) 0) as "#Hend".
    { have H := scanned_bound bs. iApply (loc_in_bounds_offset with "Hsrc"); first done.
      all: simpl; unfold scan_size, addr in *; lia. }
    iDestruct "Hview" as "[#Hvalid _]".
    rewrite /scan_count. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Hbase with "Hbase"). iIntros "Hbase".
    destruct (val_of_Z_is_Some None _ _ Hrange) as [v Hv].
    iApply (wp_ptr_diff _ _ _ _ _ _ v with "Hend Hb");
      [apply val_to_of_loc|apply val_to_of_loc| |done|done|].
    - change (val_of_Z ((p.2 + scanned bs - p.2) / 1) ptrdiff_t None = Some v).
      rewrite Z.div_1_r. by replace (p.2 + scanned bs - p.2) with (scanned bs) by lia.
    - iSplit.
      + iDestruct ("Hvalid" with "HR") as "[_ Halive]".
        by iApply (alloc_alive_loc_mono with "Halive").
      + iNext. iApply (wp_integer_cast _ _ (scanned bs)); [by eapply val_to_of_Z|done|].
        iIntros (w Hw). by iApply ("Hnext" with "[] Ha Hbase HR").
  Qed.
End Cursors.
