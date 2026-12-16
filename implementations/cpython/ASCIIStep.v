From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ASCIIPrefix ASCIIMemory ASCIIOperands
  ASCIICursors ASCIIFrame ASCIISeek.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Step.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Definition scan_scratch f := (sc_word f ↦|void*| ∗ sc_read f ↦|it_layout u64|)%I.

  (* After the word shortcut the scalar load must only be executed if
     there is still input. The unaligned branch consumes no bytes here. *)
  Lemma wps_scan_step copy f R p bs Φ :
    has_layout_loc (sc_p f) void* -> has_layout_loc (sc_end f) void* -> bs ≠ [] ->
    scan_view R p bs -∗ scan_guards p bs -∗ R -∗
    sc_p f ↦ val_of_loc p -∗ scan_scratch f -∗ sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
    (∀ hd tl, ⌜bs = (hd ++ tl)%list⌝ -∗ ⌜Forall (λ b, byte_val b < 128) hd⌝ -∗
      R -∗ sc_p f ↦ val_of_loc (p +ₗ scan_size hd) -∗ scan_scratch f -∗
      sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
      WPs Goto (match tl with [] => "#4" | _ => "#5" end) {{ scan_blocks copy f, Φ }}) -∗
    WPs Goto "#3" {{ scan_blocks copy f, Φ }}.
  Proof.
    iIntros (Hp Hz Hne) "#Hview #Hguard HR Hp [Hw Hv] Hz Hnext".
    iPoseProof "Hview" as "[#Hvalid _]".
    scan_jump. wps_bind. iApply (wp_scan_alignment _ _ _ _ Hp with "Hp Hvalid HR").
    iIntros "Hp HR". case_bool_decide as Haligned.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. scan_jump.
      wps_bind. iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iApply (wps_store _ _ _ PtrOp with "Hw"); first apply val_of_loc_n_length.
      iIntros (Hw) "Hw". iApply (wps_scan_seek _ _ _ _ _ _ Hw Hz Haligned
        with "Hview Hguard HR Hw Hv Hz").
      iIntros (hd tl -> Hall) "HR Hw Hv Hz".
      iDestruct (scan_view_app with "Hview") as "[_ #Htail]".
      scan_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hw with "Hw"). iIntros "Hw".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iApply (wps_store _ _ _ PtrOp with "Hp"); first apply val_of_loc_n_length.
      iIntros (_) "Hp". wps_bind. rewrite scan_size_app -shift_loc_assoc.
      iApply (wp_scan_compare _ _ _ _ _ true _ Hw Hz with "Hw Hz Htail HR").
      iIntros "Hw Hz HR". iPoseProof (forget_pointer _ _ Hw with "Hw") as "Hw".
      destruct tl as [|b tl].
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done. scan_jump.
        by iApply ("Hnext" $! hd [] with "[] [] HR Hp [$Hw $Hv] Hz").
      + rewrite bool_decide_false; last (unfold scan_size; simpl; lia).
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. scan_jump.
        by iApply ("Hnext" $! hd (b :: tl) with "[] [] HR Hp [$Hw $Hv] Hz").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. scan_jump.
      iSpecialize ("Hnext" $! [] bs). change (scan_size []) with 0. rewrite shift_loc_0.
      destruct bs; first done.
      iApply ("Hnext" with "[] [] HR Hp [$Hw $Hv] Hz"); first done. iPureIntro. constructor.
  Qed.
End Step.
