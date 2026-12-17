From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack TwoArgs.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory ASCIICursors
  ASCIITests ASCIIBlocks UnicodeByteGuard UnicodeByteFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Words.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Lemma ub_post_skip f R hd rest :
    ub_ascii hd -> ub_post f R (hd ++ rest) = ub_post f R rest.
  Proof. intros H. by rewrite /ub_post /ub_result (ub_skip _ _ H). Qed.

  (* A high bit anywhere in the word settles the class immediately.
     Otherwise the cursor advances a whole word. The continuation only
     has to handle the partial word left by the bounds test. *)
  Lemma wps_ub_words f q R p bs :
    has_layout_loc (ub_word f) void* -> has_layout_loc (ub_end f) void* -> word_aligned p ->
    scan_view_at q R p bs -∗ scan_guards p bs -∗ R -∗
    ub_cursor f ↦|void*| -∗ ub_saved f ↦|void*| -∗
    ub_word f ↦ val_of_loc p -∗ ub_value f ↦|it_layout u64| -∗
    ub_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
    (∀ hd tl, ⌜bs = (hd ++ tl)%list⌝ -∗ ⌜ub_ascii hd⌝ -∗ R -∗
      ub_cursor f ↦|void*| -∗ ub_saved f ↦|void*| -∗
      ub_word f ↦ val_of_loc (p +ₗ scan_size hd) -∗ ub_value f ↦|it_layout u64| -∗
      ub_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
      WPs Goto "#10" {{ ub_blocks f, ub_post f R tl }}) -∗
    WPs Goto "#8" {{ ub_blocks f, ub_post f R bs }}.
  Proof.
    intros Ha Hz. revert p.
    induction bs as [bs IH] using (well_founded_induction (well_founded_ltof _ (@length byte))).
    intros p Hsrc. iIntros "#Hview #Hguard HR Hi Hs Ha Hv Hz Hnext".
    indexed_jump. wps_bind.
    iApply (wp_scan_word_guard_at _ _ _ _ _ _ _ Ha Hz Hsrc with "Ha Hz Hview Hguard HR").
    iIntros "Ha Hz HR". case_bool_decide as Hfits.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      have Hfits' : (8 ≤ length bs)%nat by unfold scan_size in Hfits; lia.
      destruct (scan_block_parts _ Hfits') as [hd [tl [-> Hhd]]].
      iDestruct (scan_view_app_at with "Hview") as "[#Hhead #Htail]".
      indexed_jump. iApply (wps_scan_word_at _ _ _ _ _ _ _ _ _ _ _ Ha Hsrc Hhd with "Ha Hv Hhead HR").
      iIntros (Hv) "Ha Hv HR".
      iPoseProof (forget_int _ _ _ _ Hv (load_octets _ Hhd) with "Hv") as "Hv".
      destruct (decide (Forall (λ b, byte_val b < 128) hd)) as [Hall|Hbad].
      + indexed_jump. indexed_jump.
        iDestruct (scan_guard_here _ _ Hsrc with "Hguard") as "#Hsrc".
        iDestruct (scan_guards_app _ _ _ Hall with "Hguard") as "#Hrest".
        iApply (wps_advance _ _ 8 _ _ _ Ha with "Ha Hsrc"); first done. iIntros "Ha".
        have Hsmaller : ltof _ (@length byte) tl (hd ++ tl)%list.
        { unfold ltof. rewrite length_app. lia. }
        rewrite (scan_block_end _ _ _ Hhd) (scan_block_size _ Hhd) (ub_post_skip _ _ _ _ Hall).
        iApply (IH tl Hsmaller _ (aligned_step _ Hsrc) with "Htail Hrest HR Hi Hs Ha Hv Hz").
        iIntros (hs rest Heq Hhs) "HR Hi Hs Ha Hv Hz".
        iSpecialize ("Hnext" $! (hd ++ hs)%list rest).
        rewrite scan_size_app (scan_block_size _ Hhd) -shift_loc_assoc.
        iApply ("Hnext" with "[] [] HR Hi Hs Ha Hv Hz").
        * iPureIntro. by rewrite Heq assoc.
        * iPureIntro. by apply Forall_app.
      + indexed_jump. iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hz with "Hz") as "Hz".
        iApply (wps_ub_limit with "Hi Hz [$Ha $Hv $Hs] HR").
        symmetry. apply ub_high. intros Hall. apply Forall_app in Hall. tauto.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iSpecialize ("Hnext" $! [] bs). change (scan_size []) with 0. rewrite shift_loc_0.
      iApply ("Hnext" with "[] [] HR Hi Hs Ha Hv Hz"); first done. iPureIntro. constructor.
  Qed.
End Words.
