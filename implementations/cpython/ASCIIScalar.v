From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory
  ASCIIOperands ASCIICursors ASCIITests ASCIIFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Scalar.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_scan_write copy f R p q b old Φ :
    has_layout_loc (sc_p f) void* -> has_layout_loc (sc_q f) void* ->
    scan_view R p [b] -∗ R -∗ q ↦ [old] -∗
    sc_p f ↦ val_of_loc p -∗ sc_q f ↦ val_of_loc q -∗ sc_to f ↦|void*| -∗
    (R -∗ q ↦ [MByte b None] -∗ sc_p f ↦ val_of_loc (p +ₗ 1) -∗
      sc_q f ↦ val_of_loc (q +ₗ 1) -∗ sc_to f ↦|void*| -∗
      WPs Goto "#23" {{ scan_blocks copy f, Φ }}) -∗
    WPs Goto "#26" {{ scan_blocks copy f, Φ }}.
  Proof.
    iIntros (Ha Hq) "#Hview HR Hold Ha Hq Hto Hnext".
    iDestruct (scan_end_bounds with "Hview HR") as "#Hsrc".
    iDestruct (heap_mapsto_loc_in_bounds with "Hold") as "#Hdst".
    iAssert (loc_in_bounds (q +ₗ 1) 0) as "#Hq1".
    { iApply (loc_in_bounds_offset with "Hdst"); first done. all: simpl; unfold addr; lia. }
    scan_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hq with "Hq"). iIntros "Hq".
    iApply (wps_store _ _ _ PtrOp with "Hto"); first apply val_of_loc_n_length.
    iIntros (Hto) "Hto". iApply (wps_advance _ _ 1 _ _ _ Hq with "Hq Hq1"); first done.
    iIntros "Hq". wps_bind. iApply (wp_scan_octet _ _ _ _ _ Ha with "Ha Hview HR").
    iIntros "Ha HR". wps_bind. iApply (wp_ptr_local _ _ _ Hto with "Hto"). iIntros "Hto".
    iAssert (q ↦|it_layout u8|)%I with "[Hold]" as "Hout".
    { iExists [old]. iFrame. iSplit; first done. iPureIntro. by apply has_layout_loc_1. }
    iApply (wps_store _ _ _ (IntOp u8) with "Hout"); first done. iIntros (_) "Hout".
    iApply (wps_advance _ _ 1 _ _ _ Ha with "Ha Hsrc"); first done.
    iIntros "Ha". iPoseProof (forget_pointer _ _ Hto with "Hto") as "Hto".
    by iApply ("Hnext" with "HR Hout Ha Hq Hto").
  Qed.

  Lemma wps_scan_scalar copy f R p q bs old Φ :
    has_layout_loc (sc_p f) void* -> has_layout_loc (sc_q f) void* ->
    has_layout_loc (sc_end f) void* -> length old = length bs ->
    scan_view R p bs -∗ R -∗ q ↦ old -∗
    sc_p f ↦ val_of_loc p -∗ sc_q f ↦ val_of_loc q -∗ sc_to f ↦|void*| -∗
    sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
    (R -∗ q ↦ scan_output bs old -∗ sc_p f ↦ val_of_loc (p +ₗ scanned bs) -∗
      sc_q f ↦|void*| -∗ sc_to f ↦|void*| -∗ sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
      WPs Goto "#25" {{ scan_blocks copy f, Φ }}) -∗
    WPs Goto "#23" {{ scan_blocks copy f, Φ }}.
  Proof.
    intros Ha Hq Hz. revert p q old. induction bs as [|b bs IH]; intros p q old Hlen;
      iIntros "#Hview HR Hold Ha Hq Hto Hz Hnext";
      scan_jump; wps_bind.
    - iApply (wp_scan_compare _ _ _ _ _ false _ Ha Hz with "Ha Hz Hview HR").
      iIntros "Ha Hz HR". iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iPoseProof (forget_pointer _ _ Hq with "Hq") as "Hq".
      rewrite /scanned /scan_output. change (scan_size (scan_prefix [])) with 0.
      rewrite shift_loc_0. by iApply ("Hnext" with "HR Hold Ha Hq Hto Hz").
    - iApply (wp_scan_compare _ _ _ _ _ false _ Ha Hz with "Ha Hz Hview HR").
      iIntros "Ha Hz HR".
      rewrite bool_decide_true; last (unfold scan_size; simpl; lia).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct (scan_view_app _ _ [b] bs with "Hview") as "[#Hhead #Htail]".
      scan_jump. iApply (wps_scan_test _ _ _ _ _ _ _ _ _ Ha with "Ha Hhead HR").
      iIntros "Ha HR". destruct (decide (byte_val b < 128)) as [Hb|Hb].
      + scan_jump. destruct old as [|o old]; first done.
        have Hfront : Forall (λ x, byte_val x < 128) [b] by constructor; [done|constructor].
        rewrite heap_mapsto_cons. iDestruct "Hold" as "[Ho Hold]".
        iApply (wps_scan_write _ _ _ _ _ _ _ _ Ha Hq with "Hhead HR Ho Ha Hq Hto").
        iIntros "HR Ho Ha Hq Hto".
        have Htail : length old = length bs by simpl in Hlen; lia.
        have Hend : p +ₗ scan_size (b :: bs) = (p +ₗ 1) +ₗ scan_size bs.
        { rewrite shift_loc_assoc. f_equal. unfold scan_size. simpl. lia. }
        rewrite Hend. iApply (IH (p +ₗ 1) (q +ₗ 1) _ Htail with "Htail HR Hold Ha Hq Hto Hz").
        iIntros "HR Hold Ha Hq Hto Hz".
        rewrite (scan_output_app [b] bs [o] old Hfront) // (scanned_app [b] bs Hfront)
          -shift_loc_assoc heap_mapsto_app.
        by iApply ("Hnext" with "HR [$Ho $Hold] Ha Hq Hto Hz").
      + scan_jump. iPoseProof (forget_pointer _ _ Hq with "Hq") as "Hq".
        have Hstop : scan_prefix (b :: bs) = [] by cbn [scan_prefix]; rewrite decide_False.
        rewrite /scanned /scan_output Hstop. change (scan_size []) with 0.
        rewrite shift_loc_0. by iApply ("Hnext" with "HR Hold Ha Hq Hto Hz").
  Qed.
End Scalar.
