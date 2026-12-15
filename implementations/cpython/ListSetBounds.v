From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck Payload
  IndexBounds IndexError IndexRead ListCells ListSetFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Bounds.
  Context `{!refinedcG Σ}.

  Lemma wps_setitem_check env msg xdec f p t flags n iv i Φ :
    has_layout_loc (si_receiver f) void* -> has_layout_loc (si_index f) (it_layout i64) ->
    feature flags (1 ≪ 25) = true -> val_to_Z iv i64 = Some i -> 0 ≤ n ->
    array_checks env -∗ valid_index_at (idx_valid env) i -∗
    object_type p t -∗ type_flags t flags -∗ list_size_cell p n -∗
    si_receiver f ↦ val_of_loc p -∗ si_index f ↦ iv -∗ si_self f ↦|void*| -∗
    (⌜has_layout_loc (si_self f) void*⌝ -∗
      object_type p t -∗ type_flags t flags -∗ list_size_cell p n -∗
      si_receiver f ↦|void*| -∗ si_index f ↦ iv -∗ si_self f ↦ val_of_loc p -∗
      WPs Goto (if in_range i n then "#4" else "#3") {{ setitem_blocks env msg xdec f, Φ }}) -∗
    WPs Goto "#0" {{ setitem_blocks env msg xdec f, Φ }}.
  Proof.
    iIntros (Ha Hb Hflag Hiv Hn) "(#Htype & #Hfeat & #Hsize) #Hcheck Hp Hflags Hn Ha Hb Hs Hnext".
    iPoseProof (read_receiver_type _ _ p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeat Hget") as "#Hread".
    setitem_jump. wps_bind. iApply wp_right_operand.
    iApply ("Hread" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
    rewrite Hflag in Hv. iApply (wp_int_eq _ _ _ 0 1); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. setitem_jump. setitem_jump.
    iPoseProof (read_local _ p Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    wps_bind. iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
    iIntros (Hs) "Hs". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    wps_bind. iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hb Hiv with "Hb"). iIntros "Hb".
    iPoseProof (read_list_size _ p n with "Hsize") as "#Hlen".
    iPoseProof (read_size_call _ _ _ _ _ Hs with "Hlen") as "#Hcall".
    iApply ("Hcall" with "[$Hs $Hn]"). iIntros (nv Hnv) "[Hs Hn]".
    iPoseProof ("Hcheck" $! iv nv n with "[] [] []") as "#Htest"; try done.
    iApply ("Htest" with "[]"); first done. iIntros (u Hu) "_".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z (in_range i n))); [done|done|]. iNext.
    iPoseProof ("Hnext" with "[] Hp Hflags Hn Ha Hb Hs") as "Hnext"; first done.
    destruct (in_range i n).
    - by iApply (wps_if _ _ _ _ _ _ _ 0).
    - by iApply (wps_if _ _ _ _ _ _ _ 1).
  Qed.
End Bounds.
