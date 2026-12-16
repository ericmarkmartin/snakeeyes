From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory
  ASCIICursors ASCIITests ASCIIFrame ASCIIBlocks.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Aligned.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_scan_words copy f R p q bs old Φ :
    has_layout_loc (sc_aligned f) void* -> has_layout_loc (sc_q f) void* ->
    has_layout_loc (sc_end f) void* ->
    word_aligned p -> word_aligned q -> length old = length bs ->
    scan_view R p bs -∗ scan_guards p bs -∗ R -∗ q ↦ old -∗
    sc_aligned f ↦ val_of_loc p -∗ sc_q f ↦ val_of_loc q -∗ sc_p f ↦|void*| -∗
    sc_to f ↦|void*| -∗ sc_value f ↦|it_layout u64| -∗
    sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
    (⌜has_layout_loc (sc_p f) void*⌝ -∗ R -∗ q ↦ scan_output bs old -∗
      sc_p f ↦ val_of_loc (p +ₗ scanned bs) -∗ sc_aligned f ↦|void*| -∗
      sc_q f ↦|void*| -∗ sc_to f ↦|void*| -∗ sc_value f ↦|it_layout u64| -∗
      sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
      WPs Goto "#25" {{ scan_blocks copy f, Φ }}) -∗
    WPs Goto "#20" {{ scan_blocks copy f, Φ }}.
  Proof.
    intros Ha Hq Hz. revert p q old.
    induction bs as [bs IH] using (well_founded_induction (well_founded_ltof _ (@length byte))).
    intros p q old Hsrc Hdest Hlen.
    iIntros "#Hview #Hguard HR Hold Ha Hq Hp Hto Hv Hz Hnext".
    scan_jump. wps_bind.
    iApply (wp_scan_word_guard _ _ _ _ _ _ Ha Hz Hsrc with "Ha Hz Hview Hguard HR").
    iIntros "Ha Hz HR". case_bool_decide as Hfits.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      have Hfits' : (8 ≤ length bs)%nat by unfold scan_size in Hfits; lia.
      destruct (scan_block_parts _ Hfits') as [hd [tl [-> Hhd]]].
      iDestruct (scan_view_app with "Hview") as "[#Hhead #Htail]".
      scan_jump. iApply (wps_scan_word _ _ _ _ _ _ _ _ _ _ Ha Hsrc Hhd with "Ha Hv Hhead HR").
      iIntros (Hv) "Ha Hv HR". destruct (decide (Forall (λ b, byte_val b < 128) hd)) as [Hall|Hbad].
      + scan_jump. destruct (scan_block_parts old ltac:(lia)) as [left [right [-> Hleft]]].
        iDestruct (scan_guard_here _ _ Hsrc with "Hguard") as "#Hsrc".
        iDestruct (scan_guards_app _ _ _ Hall with "Hguard") as "#Hrest".
        iEval (rewrite heap_mapsto_app Hleft) in "Hold". iDestruct "Hold" as "[Hleft Hright]".
        iApply (wps_scan_write_word _ _ _ _ _ _ _ Ha Hq Hv Hdest Hhd Hleft
          with "Hsrc Hleft Ha Hq Hv").
        iIntros "Hleft Ha Hq Hv".
        have Hsmaller : ltof _ (@length byte) tl (hd ++ tl)%list.
        { unfold ltof. rewrite length_app. lia. }
        have Hright : length right = length tl by rewrite !length_app in Hlen; lia.
        rewrite (scan_block_end _ _ _ Hhd) (scan_block_size _ Hhd).
        iApply (IH tl Hsmaller (p +ₗ 8) (q +ₗ 8) _ (aligned_step _ Hsrc)
          (aligned_step _ Hdest) Hright with "Htail Hrest HR Hright Ha Hq Hp Hto Hv Hz").
        iIntros (Hp) "HR Hright Hp Ha Hq Hto Hv Hz".
        rewrite (scan_output_app hd tl left right Hall ltac:(lia)) (scanned_app hd tl Hall)
          (scan_block_size _ Hhd) -shift_loc_assoc heap_mapsto_app /scan_bytes length_fmap Hhd.
        by iApply ("Hnext" with "[] HR [$Hleft $Hright] Hp Ha Hq Hto Hv Hz").
      + scan_jump. iPoseProof (forget_int _ _ _ _ Hv (load_octets _ Hhd) with "Hv") as "Hv".
        iApply (wps_scan_remainder _ _ _ _ _ _ _ _ Ha Hq Hz Hlen
          with "Hview HR Hold Ha Hq Hp Hto Hz").
        iIntros (Hp) "HR Hout Hp Ha Hq Hto Hz".
        by iApply ("Hnext" with "[] HR Hout Hp Ha Hq Hto Hv Hz").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_scan_remainder _ _ _ _ _ _ _ _ Ha Hq Hz Hlen
        with "Hview HR Hold Ha Hq Hp Hto Hz").
      iIntros (Hp) "HR Hout Hp Ha Hq Hto Hz".
      by iApply ("Hnext" with "[] HR Hout Hp Ha Hq Hto Hv Hz").
  Qed.
End Aligned.
