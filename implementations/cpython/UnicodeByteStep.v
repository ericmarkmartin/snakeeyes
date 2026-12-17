From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack TwoArgs.
From SnakeEyes.CPython Require Import ASCIIPrefix ASCIIMemory ASCIIOperands ASCIICursors
  UnicodeByteGuard UnicodeByteFrame UnicodeByteWords.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Step.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Lemma wps_ub_step f q R p bs :
    has_layout_loc (ub_cursor f) void* -> has_layout_loc (ub_end f) void* -> bs ≠ [] ->
    scan_view_at q R p bs -∗ ub_ready p bs -∗ R -∗
    ub_cursor f ↦ val_of_loc p -∗ ub_temps f -∗ ub_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
    (∀ hd b tl, ⌜bs = (hd ++ b :: tl)%list⌝ -∗ ⌜ub_ascii hd⌝ -∗
      R -∗ ub_cursor f ↦ val_of_loc (p +ₗ scan_size hd) -∗ ub_temps f -∗
      ub_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
      WPs Goto "#4" {{ ub_blocks f, ub_post f R (b :: tl) }}) -∗
    WPs Goto "#2" {{ ub_blocks f, ub_post f R bs }}.
  Proof.
    iIntros (Hp Hz Hne) "#Hview #Hready HR Hp (Hw & Hv & Hs) Hz Hnext".
    iPoseProof "Hview" as "[#Hvalid _]".
    indexed_jump. wps_bind. iApply (wp_scan_alignment _ _ _ _ Hp with "Hp Hvalid HR").
    iIntros "Hp HR". case_bool_decide as Haligned.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump.
      iDestruct (ub_ready_here _ _ Hne Haligned with "Hready") as "#Hguard".
      wps_bind. iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iApply (wps_store _ _ _ PtrOp with "Hw"); first apply val_of_loc_n_length.
      iIntros (Hw) "Hw". iDestruct (forget_pointer _ _ Hp with "Hp") as "Hp".
      iApply (wps_ub_words _ _ _ _ _ Hw Hz Haligned with "Hview Hguard HR Hp Hs Hw Hv Hz").
      iIntros (hd tl -> Hall) "HR Hp Hs Hw Hv Hz".
      iDestruct (scan_view_app_at with "Hview") as "[_ #Htail]".
      indexed_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hw with "Hw"). iIntros "Hw".
      iApply (wps_store _ _ _ PtrOp with "Hp"); first apply val_of_loc_n_length.
      iIntros (_) "Hp". wps_bind. rewrite scan_size_app -shift_loc_assoc.
      iApply (wp_scan_compare_at _ _ _ _ _ _ true _ Hp Hz with "Hp Hz Htail HR").
      iIntros "Hp Hz HR". iDestruct (forget_pointer _ _ Hw with "Hw") as "Hw".
      destruct tl as [|b tl].
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump. indexed_jump.
        iDestruct (forget_pointer _ _ Hp with "Hp") as "Hp".
        iDestruct (forget_pointer _ _ Hz with "Hz") as "Hz".
        by iApply (wps_ub_limit with "Hp Hz [$Hw $Hv $Hs] HR").
      + rewrite bool_decide_false; last (unfold scan_size; simpl; lia).
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
        by iApply ("Hnext" $! hd b tl with "[] [] HR Hp [$Hw $Hv $Hs] Hz").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
      destruct bs as [|b tl]; first done.
      iSpecialize ("Hnext" $! [] b tl). change (scan_size []) with 0. rewrite shift_loc_0.
      iApply ("Hnext" with "[] [] HR Hp [$Hw $Hv $Hs] Hz"); first done. iPureIntro. constructor.
  Qed.
End Step.
