From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory
  ASCIICursors ASCIITests ASCIIFrame ASCIIBlocks.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Seek.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  (* An initially unaligned source may become aligned after a few bytes.
     The inner loop then advances over full ASCII words without writing. *)
  Lemma wps_scan_seek copy f R p bs Φ :
    has_layout_loc (sc_word f) void* -> has_layout_loc (sc_end f) void* ->
    word_aligned p ->
    scan_view R p bs -∗ scan_guards p bs -∗ R -∗
    sc_word f ↦ val_of_loc p -∗ sc_read f ↦|it_layout u64| -∗
    sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
    (∀ hd tl, ⌜bs = (hd ++ tl)%list⌝ -∗ ⌜Forall (λ b, byte_val b < 128) hd⌝ -∗
      R -∗ sc_word f ↦ val_of_loc (p +ₗ scan_size hd) -∗ sc_read f ↦|it_layout u64| -∗
      sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
      WPs Goto "#12" {{ scan_blocks copy f, Φ }}) -∗
    WPs Goto "#10" {{ scan_blocks copy f, Φ }}.
  Proof.
    intros Ha Hz. revert p.
    induction bs as [bs IH] using (well_founded_induction (well_founded_ltof _ (@length byte))).
    intros p Hsrc. iIntros "#Hview #Hguard HR Ha Hv Hz Hnext".
    scan_jump. wps_bind.
    iApply (wp_scan_word_guard _ _ _ _ _ _ Ha Hz Hsrc with "Ha Hz Hview Hguard HR").
    iIntros "Ha Hz HR". case_bool_decide as Hfits.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      have Hfits' : (8 ≤ length bs)%nat by unfold scan_size in Hfits; lia.
      destruct (scan_block_parts _ Hfits') as [hd [tl [-> Hhd]]].
      iDestruct (scan_view_app with "Hview") as "[#Hhead #Htail]".
      scan_jump. iApply (wps_scan_word _ _ _ _ _ _ _ _ _ _ Ha Hsrc Hhd with "Ha Hv Hhead HR").
      iIntros (Hv) "Ha Hv HR".
      iPoseProof (forget_int _ _ _ _ Hv (load_octets _ Hhd) with "Hv") as "Hv".
      destruct (decide (Forall (λ b, byte_val b < 128) hd)) as [Hall|Hbad].
      + scan_jump. scan_jump.
        iDestruct (scan_guard_here _ _ Hsrc with "Hguard") as "#Hsrc".
        iDestruct (scan_guards_app _ _ _ Hall with "Hguard") as "#Hrest".
        iApply (wps_advance _ _ 8 _ _ _ Ha with "Ha Hsrc"); first done. iIntros "Ha".
        have Hsmaller : ltof _ (@length byte) tl (hd ++ tl)%list.
        { unfold ltof. rewrite length_app. lia. }
        rewrite (scan_block_end _ _ _ Hhd) (scan_block_size _ Hhd).
        iApply (IH tl Hsmaller _ (aligned_step _ Hsrc) with "Htail Hrest HR Ha Hv Hz").
        iIntros (hs rest Heq Hhs) "HR Ha Hv Hz".
        iSpecialize ("Hnext" $! (hd ++ hs)%list rest).
        rewrite scan_size_app (scan_block_size _ Hhd) -shift_loc_assoc.
        iApply ("Hnext" with "[] [] HR Ha Hv Hz").
        * iPureIntro. by rewrite Heq assoc.
        * iPureIntro. by apply Forall_app.
      + scan_jump. iSpecialize ("Hnext" $! [] (hd ++ tl)%list).
        change (scan_size []) with 0. rewrite shift_loc_0.
        iApply ("Hnext" with "[] [] HR Ha Hv Hz"); first done. iPureIntro. constructor.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iSpecialize ("Hnext" $! [] bs). change (scan_size []) with 0. rewrite shift_loc_0.
      iApply ("Hnext" with "[] [] HR Ha Hv Hz"); first done. iPureIntro. constructor.
  Qed.
End Seek.
