From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Memory Ssize Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Thread Fields SizeDispatch Payload ReserveCells ListCells ListSlots
  ListWrite ListResizeFrame ListResizeTarget ListGrowthRound ListExtendCode ListExtendFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition exact_slots (n : Z) := (n + 1) / 2 * 2.
Definition extension_capacity (base : loc) m n cap :=
  if decide (base = NULL_loc) then exact_slots n else resize_capacity m (m+n) cap.

Lemma exact_slots_bounds n : n ≤ exact_slots n ≤ n+1.
Proof. unfold exact_slots. lia. Qed.

Lemma extension_capacity_room base m n cap :
  (base = NULL_loc -> m = 0) -> 0 < m+n ≤ max_int i64 ->
  m+n ≤ extension_capacity base m n cap.
Proof.
  intros Hempty Hfit. rewrite /extension_capacity. case_decide.
  - have Hn := exact_slots_bounds n. specialize (Hempty ltac:(done)). lia.
  - by apply resize_capacity_room.
Qed.

Section Space.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma slots_address base xs cap :
    list_slots token base xs cap -∗
    if decide (base = NULL_loc)
    then ⌜xs = [] ∧ cap = 0⌝%I else loc_in_bounds base 0.
  Proof.
    iDestruct 1 as (old [_ Hdata]) "Hblock". destruct old.
    - iDestruct "Hblock" as "[_ Hbytes]".
      iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hb".
      case_decide; last done. subst base.
      iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _]. done.
    - iDestruct "Hblock" as %->. rewrite decide_True; done.
  Qed.

  Definition extension_adjust p base (xs : list loc) cap target after (R S : iProp Σ) :=
    resize_adjustment p base (length xs) target cap after
      (list_slots token base xs cap ∗ R)%I (λ fresh, (list_slots token fresh xs after ∗ S)%I).

  (* list_preallocate_exact leaves ob_size unchanged. Only list_resize
     returns with the new length already published. *)
  Definition extension_space e p base (xs : list loc) cap n R S : iProp Σ :=
    (list_header p base (length xs) cap -∗ list_slots token base xs cap -∗
     if decide (base = NULL_loc) then
       fntbl_entry (xe_set e) impl_Py_SET_SIZE ∗
       ∀ nv, ⌜val_to_Z nv i64 = Some n⌝ -∗
         WP call_index (xe_pre e) p nv
           {{ extension_adjust p base xs cap 0 (exact_slots n) R S }}
     else
       ∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (length xs) + n)%Z⌝ -∗
         WP call_index (xe_resize e) p v
           {{ extension_adjust p base xs cap (Z.of_nat (length xs)+n)
             (resize_capacity (length xs) (Z.of_nat (length xs)+n) cap) R S }})%I.

  Definition extension_data f p q m n :=
    (extension_args f p q ∗ extension_scratch f ∗ number (xf_m f) m ∗ number (xf_n f) n)%I.

  Definition extension_next e f p q base (xs : list loc) cap n (R S : iProp Σ) Φ :=
    let m := Z.of_nat (length xs) in let after := extension_capacity base m n cap in
    ((list_header p base m cap -∗ list_slots token base xs cap -∗ R -∗ Φ (i2v (-1) i32)) ∧
     (∀ fresh, list_header p fresh (m+n) after -∗ list_slots token fresh xs after -∗
       S -∗ extension_data f p q m n -∗
       WPs Goto "#2" {{ extension_blocks e f, extension_post e f Φ }}))%I.

  Lemma extension_data_close e f p q m n Φ v :
    extension_data f p q m n -∗ Φ v -∗ extension_post e f Φ v.
  Proof.
    iIntros "(Hargs & Hscratch & Hm & Hn) HΦ".
    iPoseProof (number_layout with "Hm") as "Hm".
    iPoseProof (number_layout with "Hn") as "Hn".
    by iApply (extension_close _ _ p q with "[$Hargs $Hscratch $Hm $Hn] HΦ").
  Qed.

  Lemma wps_extension_error e f p q m n Φ :
    extension_data f p q m n -∗ Φ (i2v (-1) i32) -∗
    WPs Return (UnOp NegOp (IntOp i32) (i2v 1 i32))
      {{ extension_blocks e f, extension_post e f Φ }}.
  Proof.
    iIntros "Hdata HΦ". wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. by iApply (extension_data_close with "Hdata HΦ").
  Qed.

  Lemma wps_extension_pre e f p q n R S Φ :
    extension_data f p q 0 n -∗ list_header p NULL_loc 0 0 -∗
    list_slots token NULL_loc [] 0 -∗ extension_space e p NULL_loc [] 0 n R S -∗
    extension_next e f p q NULL_loc [] 0 n R S Φ -∗
    WPs Goto "#6" {{ extension_blocks e f, extension_post e f Φ }}.
  Proof.
    iIntros "([[%Ha Ha] Hb] & Hscratch & Hm & Hn) Hheader Hslots Hspace Hnext".
    iDestruct "Hn" as (nv [Hn Hnv]) "Hn".
    rewrite /extension_space /extension_next /extension_capacity decide_True; last done.
    iDestruct ("Hspace" with "Hheader Hslots") as "[Hset Hpre]".
    extension_jump. wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hn Hnv with "Hn"). iIntros "Hn".
    iSpecialize ("Hpre" $! nv with "[]"); first done.
    iApply (wp_wand with "Hpre"). iIntros (ret) "Hresult".
    iDestruct "Hresult" as "[(-> & Hheader & Hslots & HR)|[-> Hfresh]]".
    - iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. extension_jump.
      iDestruct "Hnext" as "[Hfail _]".
      iApply (wps_extension_error _ _ p q 0 n with "[Ha Hb Hscratch Hm Hn]
        (Hfail Hheader Hslots HR)").
      rewrite /extension_data /extension_args. iFrame "Hb Hscratch Hm". iSplitL "Ha";
        [by iFrame|iExists nv; by iFrame].
    - iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. extension_jump. extension_jump.
      iDestruct "Hfresh" as (fresh) "([Hsize Htail] & Hslots & HS)".
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local _ p Ha) as "#Hself". iPoseProof (read_cast with "Hself") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hn Hnv with "Hn"). iIntros "Hn".
      iApply (wp_wand with "[Hsize Hset]").
      { by iApply (wp_Py_SET_SIZE _ _ _ _ _ Hnv with "Hset Hsize"). }
      iIntros (v) "Hsize". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iDestruct "Hnext" as "[_ Hnext]".
      iEval (rewrite decide_True; last done) in "Hnext".
      iApply ("Hnext" $! fresh with "[Hsize Htail] Hslots HS").
      { iSplitL "Hsize"; done. }
      rewrite /extension_data /extension_args. iFrame "Hb Hscratch Hm". iSplitL "Ha";
        [by iFrame|iExists nv; by iFrame].
  Qed.

  Lemma wps_extension_resize e f p q base xs cap n R S Φ :
    let m := Z.of_nat (length xs) in
    base ≠ NULL_loc -> 0 < m+n ≤ max_int i64 ->
    extension_data f p q m n -∗ list_header p base m cap -∗
    list_slots token base xs cap -∗ extension_space e p base xs cap n R S -∗
    extension_next e f p q base xs cap n R S Φ -∗
    WPs Goto "#10" {{ extension_blocks e f, extension_post e f Φ }}.
  Proof.
    intros m Hbase Hfit.
    iIntros "([[%Ha Ha] Hb] & Hscratch & Hm & Hn) Hheader Hslots Hspace Hnext".
    iDestruct "Hm" as (mv [Hm Hmv]) "Hm".
    iDestruct "Hn" as (nv [Hn Hnv]) "Hn".
    rewrite /extension_space /extension_next /extension_capacity decide_False; last done.
    iSpecialize ("Hspace" with "Hheader Hslots").
    extension_jump. wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hm Hmv with "Hm"). iIntros "Hm".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hn Hnv with "Hn"). iIntros "Hn".
    iApply (wp_int_arithop _ _ _ _ m n (m+n)); [done|done|done| |].
    { change (0 < m+n ≤ 2^63-1) in Hfit. change (-2^63 ≤ m+n ≤ 2^63-1). lia. }
    iIntros (v Hv). iNext. have Hval := val_to_of_Z _ _ _ _ Hv.
    iSpecialize ("Hspace" $! v with "[]"); first done.
    iApply (wp_wand with "Hspace"). iIntros (ret) "Hresult".
    iDestruct "Hresult" as "[(-> & Hheader & Hslots & HR)|[-> Hfresh]]".
    - iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. extension_jump.
      iDestruct "Hnext" as "[Hfail _]".
      iApply (wps_extension_error _ _ p q m n with "[Ha Hb Hscratch Hm Hn]
        (Hfail Hheader Hslots HR)").
      rewrite /extension_data /extension_args. iFrame "Hb Hscratch". iSplitL "Ha"; first by iFrame.
      iSplitL "Hm"; [iExists mv|iExists nv]; by iFrame.
    - iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. extension_jump.
      iDestruct "Hfresh" as (fresh) "(Hheader & Hslots & HS)".
      iDestruct "Hnext" as "[_ Hnext]".
      iEval (rewrite decide_False; last done) in "Hnext".
      iApply ("Hnext" $! fresh with "Hheader Hslots HS").
      rewrite /extension_data /extension_args. iFrame "Hb Hscratch". iSplitL "Ha"; first by iFrame.
      iSplitL "Hm"; [iExists mv|iExists nv]; by iFrame.
  Qed.

  Lemma wps_extension_space e f p q base xs cap n R S Φ :
    let m := Z.of_nat (length xs) in
    0 < m+n ≤ max_int i64 ->
    fntbl_entry (xe_size e) impl_Py_SIZE -∗
    extension_args f p q -∗ extension_scratch f -∗
    xf_m f ↦|it_layout i64| -∗ number (xf_n f) n -∗
    list_header p base m cap -∗ list_slots token base xs cap -∗
    extension_space e p base xs cap n R S -∗ extension_next e f p q base xs cap n R S Φ -∗
    WPs Goto "#1" {{ extension_blocks e f, extension_post e f Φ }}.
  Proof.
    intros m Hfit.
    iIntros "#Hsize [[%Ha Ha] Hb] Hscratch Hm Hn (Hlen & Hcap & Hitems) Hslots Hspace Hnext".
    iPoseProof (read_list_size _ p m with "Hsize") as "#Hraw".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hraw") as "#Hget".
    extension_jump. wps_bind. iApply ("Hget" with "[$Ha $Hlen]").
    iIntros (mv Hmv) "[Ha Hlen]".
    iApply (wps_store _ _ _ (IntOp i64) with "Hm"); first exact (val_to_Z_length _ _ _ Hmv).
    iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_items _ _ _ base with "Hself") as "#Harray".
    iApply ("Harray" with "[$Ha $Hitems]"). iIntros "[Ha Hitems]".
    iAssert (extension_data f p q m n) with "[Ha Hb Hscratch Hm Hn]" as "Hdata".
    { rewrite /extension_data /extension_args. iFrame "Hb Hscratch Hn".
      iSplitL "Ha"; [by iFrame|iExists mv; by iFrame]. }
    iAssert (list_header p base m cap) with "[$Hlen $Hcap $Hitems]" as "Hheader".
    destruct (decide (base = NULL_loc)) as [->|Hbase].
    - iAssert (⌜xs = [] ∧ cap = 0⌝)%I as %[-> ->].
      { iPoseProof (slots_address with "Hslots") as "H".
        iEval (rewrite decide_True; last done) in "H". done. }
      iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_extension_pre with "Hdata Hheader Hslots Hspace Hnext").
    - iAssert (loc_in_bounds base 0) as "#Hbounds".
      { iPoseProof (slots_address with "Hslots") as "H". iEval (rewrite decide_False; last done) in "H". done. }
      iApply (wp_test_nonnull with "Hbounds").
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply (wps_extension_resize _ _ _ _ _ _ _ _ _ _ _ Hbase Hfit with "Hdata Hheader Hslots Hspace Hnext").
  Qed.
End Space.
